"""Finite matrix and Gram-matrix stress tests for the proof, never used as proof.

Factor order in tensor products is site 0 at the right. The augmented
state has both extra pins in the zero state. Complex vectors are allowed.
"""
from sectors import save, evaluate
from matched import tilted
import numpy as np
from scipy.linalg import eigvalsh, eigh, eigvals

SEED = 146513
X = np.array([[0, 1], [1, 0]], complex)
Z = np.diag([1., -1.])
Y = np.array([[0, -1j], [1j, 0]])
J = -1j*Y


def tensor(seq):
    ret = np.asarray([[1.]])
    for v in reversed(seq):
        ret = np.kron(ret, v)
    return ret


def loc(m, i, a):
    return tensor([a if i == k else np.eye(2) for k in range(m)])


def objects(n, edges):
    L = np.zeros((n, n))
    source = np.zeros(n)
    for i, j, c in edges:
        L[i, i] += c
        if j == n:
            source[i] += c
        if j < n:
            L[j, j] += c
            L[i, j] -= c
            L[j, i] -= c
    h = np.r_[np.linalg.solve(L, source), 1., 0.]
    m = n+2
    xx, yy, zz = ([loc(m, k, M) for k in range(m)] for M in (X, Y, Z))
    I = np.eye(1 << m)
    parts = []
    for i, j, c in edges:
        # Define P by permutations of basis labels, independently of Pauli identities.
        a = np.arange(1 << m)
        swap = a ^ ((((a >> i) ^ (a >> j)) & 1) * ((1 << i)+(1 << j)))
        D = I-I[swap]
        parts.append((i, j, c, h[i]-h[j], D, I-yy[i]@yy[j],
                      xx[i]@zz[j]-zz[i]@xx[j]))
    return h, xx, yy, zz, parts


def rotated(n, parts, angle):
    size = 1 << n
    block = np.s_[:size, :size]
    H = np.zeros((size, size), complex)
    for _, _, c, d, D, V, A in parts:
        a = angle*d
        H += c*(np.cos(2*a)*D[block]+np.sin(a)**2*V[block]
                + np.cos(a)*np.sin(a)*A[block])
    return H


def bare(n, edges, angle):
    I = np.eye(1 << n)
    ret = np.zeros_like(I)
    for i, j, c in edges:
        if j < n:
            a = np.arange(1 << n)
            dest = a ^ ((((a >> i) ^ (a >> j)) & 1) * ((1 << i)+(1 << j)))
            ret += c*(I-I[dest])
        else:
            t = angle if j == n else 0
            state = [np.cos(t), np.sin(t)]
            ret = ret+c*(I-loc(n, i, np.outer(state, state)))
    return ret


def quad(u, a):
    return np.vdot(u, a@u).real


def gram(psi, axis, parts, G, pair, centered):
    B = np.column_stack([(A@psi)-quad(psi, A)*psi if centered else A@psi
                         for A in axis])
    T = np.real(B.conj().T@B)
    values, vv = eigh(T)
    lo = (vv*np.minimum(values, 4))@vv.T
    hi = T-lo
    E = low = high = error = neg = s_lo = 0.
    for i, j, c, d, D, _, _ in parts:
        e = quad(psi, D)
        E += c*e
        s = c*d**2
        a = 1-quad(psi, axis[i]@axis[j])-2*e
        g = np.eye(len(axis))[i]-np.eye(len(axis))[j]
        v = (axis[i]-axis[j])@D@psi
        error = max(error, np.max(np.abs(T@g-a*g-np.real(B.conj().T@v))))
        assert np.vdot(v, v).real <= 8*e+1e-10
        off = [k for k in range(len(axis)) if k not in (i, j)]
        L = np.linalg.norm((lo@g)[off])**2
        H = g@hi@g
        assert L <= 32*e+1e-10 and H <= 8*e+1e-10
        low += c*L
        high += c*H
        neg += s*abs(hi[i, j])
        s_lo += s*abs(lo[i, j])
    assert s_lo <= np.sqrt(max(0., G*pair*low))+1.e-10
    assert neg <= high/8+1.e-9 and high <= 8*E+1.e-9
    assert error < 1.e-10
    return error, low/E, high/E, max(values)


def example(rng, n, edges, trial):
    h, x, y, z, parts = objects(n, edges)
    g = evaluate(n, edges, False)
    G, eps, pair = g["G"], g["excess"], g["pairs"]
    A, B = tilted(n, edges)
    psi = np.zeros(1 << (n+2), complex)
    if trial == 0:
        # A coherent cat gives a large eigenvalue in the centered Gram matrix.
        psi[0] = psi[(1 << n)-1] = 2**(-.5)
    else:
        psi[:1 << n] = rng.normal(size=1 << n)+1j*rng.normal(size=1 << n)
        psi /= np.linalg.norm(psi)
    tests = [gram(psi, y, parts, G, pair, False),
             gram(psi, z, parts, G, pair, True)]
    matrix_error = branch_error = 0.
    for theta in [.12+.19j, .24j, .48j, 1.15j, .25, .6, 1.3, np.pi/2]:
        H = rotated(n, parts, theta)
        U = tensor([np.cos(theta*t)*np.eye(2)+np.sin(theta*t)*J for t in h[:n]])
        R = U.T@bare(n, edges, theta)@U
        matrix_error = max(matrix_error, np.max(abs(H-R)))
        # Numerical abscissa bounds every (possibly nonnormal) eigenvalue.
        if abs(theta) <= .25:
            high = np.real(theta**2)-eigvalsh((H+H.conj().T)/2)[0]/G
            assert high <= 12*eps*abs(theta)**4+1.e-10
        if np.real(theta)*np.imag(theta) == 0:
            value = max(eigvals(A+np.cos(theta)**2*B).real)
            ground = min(eigvals(H).real)
            branch_error = max(branch_error, abs(value+ground))
            diff = value/G + np.real(theta**2)
            N = int(np.ceil(64*abs(theta)))
            assert diff >= .4*eps*abs(theta)**4/N**2-2.e-10
            if np.real(theta) == 0:
                t = abs(theta)
                cap = (2*(np.sinh(t)**2-t*t)+2*t**4)*g["m"]+16*t**4*pair
                assert diff <= cap+2.e-10
    assert matrix_error < 1.e-10 and branch_error < 2.e-8
    return dict(n=n, trial=trial, G=G, eps=eps, matrix_error=matrix_error,
                eigen_error=branch_error, row_error=max(t[0] for t in tests),
                low=max(t[1] for t in tests), high=max(t[2] for t in tests),
                gram_max=max(t[3] for t in tests))


def run():
    rng = np.random.default_rng(SEED)
    rows = []
    for n in range(1, 7):
        for trial in range(6):
            edges = [(i, i+1, 1.) for i in range(n-1)]+[(0, n, 1.), (n-1, n+1, 1.)]
            if trial:
                pairs = {(i, j) for i, j, _ in edges}
                edges = [(i, j, rng.integers(1, 9)/rng.integers(1, 7)) for i in range(n)
                         for j in range(i+1, n+2) if (i, j) in pairs or rng.random() < .26]
            rows.append(example(rng, n, edges, trial))
    save("operators.csv", rows)
    print({k: max(r[k] for r in rows) for k in list(rows[0])[4:]})


if __name__ == "__main__":
    run()
