"""Two independent finite-state calculations for open symmetric exclusion.

Exact-in-time matrix exponential to floating precision vs. a closed ODE for
means, two-point functions and transfers. All randomness generates protocols,
never trajectories. See the supplement for the derivations and test gates.
"""
from itertools import combinations, combinations_with_replacement, product
from math import log
import json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.sparse import bmat, csr_matrix
from scipy.sparse.linalg import expm_multiply
from formulae import HERE, table, allowance, bound, compressed

G = 3  # early, focal, late. Group -1 denotes a discarded channel.
P, I, Q = range(G)
PAIRS = list(combinations_with_replacement(range(G), 2))
SEED = 311267
TOL = 3.e-9


def entropy(x):
    return -np.dot(x, np.log(x))


def bentropy(x):
    return -np.dot(x, np.log(x))-np.dot(1-x, np.log1p(-x))


def logit(x):
    return np.log(x)-np.log1p(-x)


def inputs():
    rng = np.random.default_rng(SEED)
    for rep in range(96):
        n = 1+rep % 5
        eq = rep % 8 == 0
        r0 = rng.uniform(.12, .88)
        m = np.full(n, r0) if eq else rng.uniform(.03, .97, n)
        steps = []
        for g in (P, P, I, I, Q, Q):
            edges = [[x, y, rng.uniform(.03, 2.5)] for x, y in combinations(range(n), 2)
                     if rng.random() < .64]
            contacts = []
            for k in range(n+1):
                x = int(rng.integers(n))
                c = rng.uniform(.08, 3.0)
                r = r0 if eq else rng.uniform(.012, .988)
                # Split the Poisson process before observing the jump.
                keep = 1. if rep % 3 == 0 else rng.uniform(.25, 1.)
                contacts.append([x, c*keep, r, g])
                if keep < 1:
                    contacts.append([x, c*(1-keep), r, -1])
            steps.append([rng.uniform(.065, 1.3), g, edges, contacts])
        yield dict(case=rep, equilibrium=eq, initial=m.tolist(), steps=steps)


def generator(bits, edges, contacts):
    """Full 2^n dynamics. Count only genuine changes. Column probability vectors."""
    nst, n = bits.shape
    idx = {tuple(b): k for k, b in enumerate(bits)}
    A = np.zeros((nst, nst))
    D, E = np.zeros((2, G, nst, nst))
    env = np.zeros(nst)
    for k, b in enumerate(bits):
        for x, y, rate in edges:
            if b[x] != b[y]:
                new = b.copy()
                new[x], new[y] = b[y], b[x]
                A[idx[tuple(new)], k] += rate
        for x, c, r, group in contacts:
            new = b.copy()
            new[x] ^= 1
            sign = 2*b[x]-1
            rate = c*(1-r if b[x] else r)
            j = idx[tuple(new)]
            A[j, k] += rate
            env[k] -= sign*rate*logit(r)
            if group >= 0:
                D[group, j, k] += sign*rate
                E[group, j, k] += rate
    A -= np.diag(A.sum(axis=0))
    nb = 1+G+len(PAIRS)
    mat = [[None]*(nb+1) for _ in range(nb+1)]
    for j in range(nb):
        mat[j][j] = csr_matrix(A)
    for j in range(G):
        mat[1+j][0] = csr_matrix(D[j])
    for k, (j, l) in enumerate(PAIRS, 1+G):
        if j == l:
            mat[k][0] = csr_matrix(E[j])
            mat[k][1+j] = csr_matrix(2*D[j])
        else:
            mat[k][1+j] = csr_matrix(D[l])
            mat[k][1+l] = csr_matrix(D[j])
    mat[-1][0] = csr_matrix(np.vstack((E.sum(axis=1), env)))
    mat[-1][-1] = csr_matrix((G+1, G+1))
    return bmat(mat, format="csr")


def count_full(proto):
    m = np.array(proto["initial"])
    bits = np.array(list(product([0, 1], repeat=len(m))))
    nst = len(bits)
    p = np.prod(np.where(bits, m, 1-m), axis=1)
    v = np.zeros(nst*(1+G+len(PAIRS))+G+1)
    v[:nst] = p
    for t, group, edges, contacts in proto["steps"]:
        A = generator(bits, edges, contacts)
        v = expm_multiply(t*A, v)
    moments = v[:-(G+1)].reshape(-1, nst)
    final = moments[0]
    mu = moments[1:1+G].sum(axis=1)
    cov = np.zeros((G, G))
    for k, (j, l) in enumerate(PAIRS, 1+G):
        cov[l, j] = cov[j, l] = moments[k].sum()-mu[j]*mu[l]
    assert abs(final.sum()-1.) < 2.e-12 and final.min() > 0
    mean = final @ bits
    K = np.outer(mean, mean)-bits.T @ (final[:, None]*bits)
    np.fill_diagonal(K, 0)
    return (mean, K, mu, cov, v[-G-1:-1], v[-1],
            entropy(final)-entropy(p)+v[-1], bits, final)


def unpack(v, n):
    m, k, s, u, cov, a, h = np.split(v, np.cumsum([n, n*n, n*G, G, G*G, G]))
    return m, k.reshape(n, n), s.reshape(G, n), u, cov.reshape(G, G), a, h


def rates(n, edges, contacts):
    B = np.zeros((n, n))
    for x, y, c in edges:
        B[x, y] += c
        B[y, x] += c
    B -= np.diag(B.sum(axis=0))
    kill, fresh, seen, density, medium = np.zeros((5, n))
    const = 0.
    for x, c, r, group in contacts:
        kill[x] += c
        fresh[x] += c*r
        medium[x] -= c*logit(r)
        const += c*r*logit(r)
        if group >= 0:
            seen[x] += c
            density[x] += c*r
    return B, B-np.diag(kill), fresh, seen, density, medium, const


def local(m, k, c, r):
    # r is the vector of rate-weighted reservoir densities (not divided by c).
    a = c*m+r-2*m*r
    q = m*(1-m)-k.sum(axis=1)
    g = c*m*m+r*(1-2*m)
    return a, q, g


def closed(proto):
    n = len(proto["initial"])
    v = np.r_[proto["initial"], np.zeros(n*n+n*G+G+G*G+G+1+G)]
    saved = []
    for t, group, edges, contacts in proto["steps"]:
        B, D, source, c, r, med, const = rates(n, edges, contacts)
        def rhs(time, v):
            m, k, s, u, cov, a, h = unpack(v, n)
            dm = D @ m+source
            dk = D @ k+k @ D+2*B*k+B*(m[:, None]-m[None, :])**2
            np.fill_diagonal(dk, 0.)
            shot, q, g = local(m, k, c, r)
            ds = s @ D
            ds[group] += g+k @ c
            du, da, dh = np.zeros(G), np.zeros(G), np.zeros(G+1)
            du[group] = c @ m-r.sum()
            da[group] = shot.sum()
            dh[0] = med @ m+const
            dh[1+group] = .5*da[group]-c @ q
            dcov = np.zeros((G, G))
            dcov[:, group] -= s @ c
            dcov[group, :] -= s @ c
            dcov[group, group] += da[group]
            return np.concatenate((dm, dk.ravel(), ds.ravel(), du, dcov.ravel(), da, dh))
        sol = solve_ivp(rhs, (0., t), v, method="DOP853", rtol=2.e-12,
                        atol=1.e-14, dense_output=True)
        assert sol.success
        saved.append((t, group, D, c, r, sol.sol, contacts))
        v = sol.y[:, -1]
    m, k, s, u, cov, a, h = unpack(v, n)
    return (m, k, u, cov, a, h[0]), h[1:], saved

def leakage(saved, n):
    """Propagate the incoming covariance with three different killing rates."""
    from scipy.linalg import expm
    _, _, s, *_ = unpack(saved[2][5](0.), n)
    start = s[P]
    T, W, M = start.copy(), start.copy(), start.copy()
    for t, group, D, c, r, sol, contacts in saved[2:4]:
        assert group == I
        U = D+np.diag(c)
        T, W = expm(t*U) @ T, expm(t*D) @ W
        def rhs(time, y):
            m, k, *_ = unpack(sol(time), n)
            _, q, _ = local(m, k, c, r)
            loss = np.zeros(n)
            for x, rate, rho, lab in contacts:
                if lab == I:
                    g = (m[x]-rho)**2+rho*(1-rho)
                    loss[x] += rate*max(0., 1.-g/q[x])
            return U @ y-loss*y
        solve = solve_ivp(rhs, (0., t), M, method="DOP853",
                          rtol=8.e-12, atol=8.e-14, max_step=t/18)
        assert solve.success
        M = solve.y[:, -1]
    b = np.zeros(n)
    for t, group, D, c, r, sol, contacts in reversed(saved[4:]):
        assert group == Q
        A = np.zeros((n+1, n+1))
        A[:n, :n] = D.T
        A[:n, -1] = c
        b = (expm(t*A) @ np.r_[b, 1.])[:-1]
    return T @ b, W @ b, M @ b


def run(proto):
    n = len(proto["initial"])
    full = count_full(proto)
    reduced, u, saved = closed(proto)
    err = max(float(np.max(np.abs(a-b))) for a, b in zip(reduced, full[:6]))
    assert err < TOL
    m, k, mu, cov, a, env, sigma, bits, final = full
    R = a[I]
    h = cov[I, I]/2
    B, F = -cov[P, I], -cov[I, Q]
    T, W, M = leakage(saved, n)
    L = R/2-h
    lam = np.zeros(G)
    cap = 0.
    for t, g, D, c, r, sol, contacts in saved:
        lam[g] += t*c.sum()
        if g == I:
            cap += t*c.max()
    assert abs(W+cov[P, Q]) < TOL
    assert min(W, M-W, T-M, L, B, F, h, cov.sum(axis=1).min()) > -TOL
    assert M*log(M/W)-M+W <= L+TOL
    assert T <= np.exp(cap)*W+TOL
    extra = min(allowance(W, L), np.expm1(cap)*W)
    delta = max(0., B-h, F-h, B+F-h-extra)
    lower = bound(R, delta)
    past = np.array([0., B, W+F])
    future = np.array([B+W, F, 0.])
    half = np.diag(cov)/2
    assert np.min(np.minimum(u+half-future, half-u-past)) >= -TOL
    joint = sum(b*compressed(r/b, (x-d)/b, (y-d)/b)
                for r, b, d, x, y in zip(a, lam, half, past, future))
    robust = sum(bound(r, max(0., x-d, y-d, delta if j == I else 0.))
                 for j, (r, d, x, y) in enumerate(zip(a, half, past, future)))
    assert max(lower, robust, joint) <= sigma+TOL
    if proto["equilibrium"]:
        assert max(abs(sigma), np.max(abs(mu)), np.max(abs(u)), robust, joint) < TOL
        assert B+F-h <= extra+TOL
    return dict(case=proto["case"], n=n, equilibrium=int(proto["equilibrium"]),
                mean=mu[I], B=B, F=F, h=h, R=R, U=u[I], attempts=lam[I],
                cap=cap, W=W, T=T, M=M, L=L, allowance=extra, D=delta,
                Sigma=sigma, lower_R=robust, lower_both=joint,
                closure_error=err, bypass_error=abs(W+cov[P, Q]),
                minimum_slack=cov.sum(axis=1).min())


if __name__ == "__main__":
    data = list(inputs())
    (HERE/"protocols.json").write_text(json.dumps(data, separators=(",", ":"))+"\n",
                                       encoding="utf-8", newline="\n")
    result = [run(proto) for proto in data]
    table("transport", result)
    print(len(result), "protocols", sum(r["equilibrium"] for r in result), "equilibrium")
    for k in ("closure_error", "bypass_error", "lower_R", "lower_both"):
        print(k, max(r[k] for r in result))
