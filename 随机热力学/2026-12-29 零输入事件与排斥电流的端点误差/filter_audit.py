"""Independent finite matrix audit of the weak local filter. No optimization is used in spectra.py."""
import math
from itertools import combinations, product
from fractions import Fraction as F
import numpy as np
from scipy.linalg import eigh
from spectra import read_exact, physical, save

X = np.array([[0., 1.], [1., 0.]])
Y = np.array([[0., -1j], [1j, 0.]])
Z = np.diag([1., -1.])
I = np.eye(2)
PAULI = np.array([X, Y, Z])
P = np.eye(4)[[0, 2, 1, 3]]
D = np.eye(4) - P
A = np.kron(X, Z)-np.kron(Z, X)
V = (np.eye(4)-np.kron(Y, Y)).real
N0 = np.array([0., 0., 1.])


def rotation(x):
    return np.array([[math.cos(x), -math.sin(x)], [math.sin(x), math.cos(x)]])


def local(b, t):
    length = np.linalg.norm(b)
    y = length*t
    return math.cosh(y)*I+(t if not length else math.sinh(y)/length)*np.tensordot(b, PAULI, 1)


def normal(b, t):
    return local(b, t).real


def populate(psi, mats):
    v = psi
    for j, a in enumerate(mats):
        v = np.moveaxis(np.tensordot(a, v, axes=(1, j)), 0, j)
    return v


def reduced(psi, *sites):
    f = np.moveaxis(psi, sites, tuple(range(len(sites)))).reshape(2**len(sites), -1)
    return f @ f.T.conj()


def gradient(psi, b, d):
    m = np.array([np.einsum("aij,ji->a", PAULI, reduced(psi, i)).real for i in range(len(b))])
    target = []
    for j, x in enumerate(b):
        r = np.linalg.norm(x)
        par = x*(m[j]@x)/r**2 if r else m[j]
        t = np.sinh(d*r)/(d*r) if r else 1.
        target.append(N0 + par+t*(m[j]-par))
    return m, np.array(target)


def check(network, edges, theta, d):
    n = network["n"]
    h = np.array([float(F(t)) for t in network["h"]])
    k = n+2
    H = physical(n, edges, theta)
    eig, vec = eigh(H)
    subspace = vec[:, eig < eig[0]+1.e-11]
    init = subspace @ (subspace.T @ np.ones(2**n))
    assert min(init) > -1.e-10
    init /= np.linalg.norm(init)
    psi = init.reshape([2]*n, order="F")
    psi = populate(psi, [rotation(-a) for a in theta*h[:n]])
    psi = np.einsum("... ,i,j -> ...ij", psi, [1., 0.], [1., 0.])
    b = np.tile(2*N0, (k, 1))
    for it in range(80):
        mats = [normal(x, d/2) for x in b]
        state = populate(psi, mats)
        state /= np.linalg.norm(state)
        m, target = gradient(state, b, d)
        err = np.max(abs(target-b))
        if err < 2.e-14:
            break
        b = target
    assert err < 2.e-14 and np.max(abs(b[n:]-2*N0)) < 1.e-11
    # Analytic gradient checked by varying a direction with all three components.
    direction = np.sin(np.arange(k*3).reshape(k, 3)+.41)
    direction /= np.linalg.norm(direction)

    def value(coeff):
        v = populate(psi, [local(x, d/2) for x in coeff])
        return math.log(np.vdot(v, v).real) - .5*d*np.sum((coeff-N0)**2)

    test = b + .17*direction
    v = populate(psi, [local(x, d/2) for x in test])
    v /= np.linalg.norm(v)
    _, test_target = gradient(v, test, d)
    analytic = d*np.sum((test_target-test)*direction)
    dt = 2.e-5
    derivative_err = abs(analytic-(value(test+dt*direction)-value(test-dt*direction))/(2*dt))
    assert derivative_err < 3.e-9
    gramcols = []
    for i in range(k):
        for j, op in enumerate(PAULI):
            col = np.moveaxis(np.tensordot(op-m[i, j]*I, state, axes=(1, i)), 0, i)
            gramcols.append(col.reshape(-1))
    cols = np.array(gramcols)
    gram = (cols.conj() @ cols.T).real
    maxev = np.linalg.eigvalsh(gram)[-1]
    assert maxev <= 1/d + 5
    unfiltered, filtered, weak = np.zeros(3), np.zeros(3), np.zeros(3)
    cost = purity = Wn = cross = Rn = sign = 0.
    U = list(map(float, map(F, network["pair_lex"])))
    J = np.zeros((k, k))
    for (i, j), u in zip(combinations(range(n), 2), U):
        J[i, j] = J[j, i] = u
    signs = np.array(list(product([1., -1.], repeat=k)))
    a = theta**2/4
    amplitudes = np.exp(.5*a*np.einsum("li,ij,lj->l", signs, J, signs))
    witness = (amplitudes/np.linalg.norm(amplitudes)).reshape([2]*k)
    UY = np.array([[1., 1.], [1j, -1j]])/math.sqrt(2.)
    witness = populate(witness, [UY]*k)
    phi = 0.
    for i, j, c in edges:
        q = theta*(h[i]-h[j])
        C = np.kron(mats[i], mats[j])
        inv = np.linalg.inv(C)
        rho, orig = reduced(state, i, j), reduced(psi, i, j)
        cert = reduced(witness, i, j)
        for t, op in enumerate([math.cos(2*q)*D, math.sin(q)**2*V, .5*math.sin(2*q)*A]):
            unfiltered[t] += c*np.trace(op@orig)
            filtered[t] += c*np.trace(op@rho)
            weak[t] += c*np.trace(C@op@inv@rho)
            phi += c*np.trace(op@cert).real
        sign += c*abs(np.trace(A@cert))
        e = np.trace(rho@D)
        cost += c*e
        s = c*(h[i]-h[j])**2
        purity += s*(2-m[i]@m[i]-m[j]@m[j])
        Wn += .5*s*(2-m[i, 2]-m[j, 2])
        cross += c*q*(b[i, 0]-b[j, 0])
        Rn += s*abs(gram[3*i+1, 3*j+1])
    G, B = [float(F(network[t])) for t in ("G", "B")]
    eps = float(F(network["excess"]))
    assert abs(cross) < 2.e-11 and Wn <= cost/2+1.e-11
    assert Rn**2 <= B*8*maxev*cost+1.e-10
    assert abs(unfiltered.sum()-eig[0]) < 1.e-10
    assert abs(weak.sum()-eig[0]) < 1.e-10
    assert sign < 1.e-10 and phi >= eig[0]-1.e-10
    assert phi/G <= theta**2-theta**4*eps/7+1.e-10
    return dict(case=network["name"], angle_fraction=2*theta/math.pi, d=d, iterations=it+1,
                fixed_point_error=err, check_gradient=derivative_err, gram_max=maxev,
                E=eig[0], rotated_cost=cost, weighted_impurity=purity, Wn=Wn,
                weighted_YY=Rn, filter_D=filtered[0], filter_V=filtered[1],
                filter_A=filtered[2], weak_D=weak[0], weak_V=weak[1], weak_A=weak[2],
                weak_error=abs(weak.sum()-eig[0]), ising_energy=phi,
                ising_ratio=(theta**2-phi/G)/(eps*theta**4))


if __name__ == "__main__":
    rows = [check(g, edges, np.pi/2*f, d) for g, edges in read_exact()
            for f in [.125, .5, .875, 1.] for d in [.01, .03]]
    save("operators", rows)
    print(len(rows), "filter checks")
    for field in ["check_gradient", "fixed_point_error", "weak_error", "gram_max", "ising_ratio"]:
        print(field, min(row[field] for row in rows), max(row[field] for row in rows))
