"""Point contacts of the open SSEP. Matrix-free unordered-pair Poisson equation."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from math import log
import numpy as np
from scipy import sparse as sp
from scipy.fft import dctn, idctn
from scipy.sparse.linalg import cg, LinearOperator, spsolve
from certify import write, evaluate, F


def geometry(d, L, kind):
    """Reflecting boxes, with contacts as pinned lattice vertices."""
    assert kind in "abcd" and d == (2 if kind in "ab" else 3)
    assert L >= 4
    shape = (L,)*d
    sites = np.arange(L**d).reshape(shape)
    left = [0]
    right = [L**d-1 if kind != "b" else L-1]
    if kind == "d":
        left += [L**i for i in range(d)]
        right += [L**d-1-L**i for i in range(d)]
    pins = np.array(left+right)
    bulk = np.setdiff1d(np.arange(L**d), pins)
    boundary = np.r_[np.ones(len(left)), np.zeros(len(right))]
    u, v = [], []
    for i in range(d):
        x = np.moveaxis(sites, i, 0)
        u.append(x[:-1].ravel())
        v.append(x[1:].ravel())
    u, v = np.concatenate(u), np.concatenate(v)
    return shape, bulk, pins, boundary, u, v


def electrostatic(d, L, kind):
    shape, bulk, pins, boundary, u, v = geometry(d, L, kind)
    n = L**d
    adj = sp.csr_matrix((np.ones(len(u)), (u, v)), shape=(n, n))
    adj += adj.T
    Lap = sp.diags(np.asarray(adj.sum(axis=1)).ravel())-adj
    Lap = Lap.tocsr()
    T = Lap[bulk][:, bulk]
    h = np.zeros(n)
    h[pins] = boundary
    h[bulk] = spsolve(T, -(Lap[bulk]@h))
    dh = abs(h[u]-h[v])
    G = dh@dh
    err = max(abs((Lap@h)[bulk]))
    assert err < 4e-12
    assert abs(G-boundary@(Lap@h)[pins]) < 4e-10
    assert np.min(h) >= -1e-12 and np.max(h) <= 1+1e-12
    assert max(dh) < 1
    w = np.minimum(h[u], h[v])-h[u]*h[v]
    local = (2/3)*np.sum(dh**4)/G
    upper = 2*np.sum(w*dh**3/(1-dh))/G
    return (shape, bulk, T, h[bulk], dh, u, v,
            dict(kind=kind, L=L, sites=len(bulk), G=G, R=1/G, local=local,
                 pair_upper=upper, cap=1/3+local+upper, max_drop=dh.max(), lap_res=err))


def pair(d, L, kind, tol=2e-11):
    shape, bulk, T, h, dh, u, v, row = electrostatic(d, L, kind)
    return solve_pairs(T, h, row, tol)


def solve_pairs(T, h, row, tol=2e-11):
    L = row["L"]
    n = len(h)
    # Off-diagonal symmetric extension, with a dummy identity on the diagonal.
    # Every unordered pair appears twice. Use a single orientation in dot products.
    a, b = sp.triu(T, k=1).nonzero()
    flat = a*n+b
    rev = b*n+a
    diagonal = np.arange(n)*(n+1)
    rhs = np.zeros(n*n)
    rhs[flat] = rhs[rev] = (h[a]-h[b])**2
    def K(x):
        m = x.reshape(n, n).copy()
        np.fill_diagonal(m, 0.)
        e = T@m
        out = (e+e.T).ravel()
        out[diagonal] = x[diagonal]
        out[flat] -= 2*x[flat]
        out[rev] -= 2*x[rev]
        return out
    # K maps symmetric arrays into symmetric arrays and CG starts at zero.
    op = LinearOperator((n*n, n*n), matvec=K, dtype=float)
    it = [0]
    def count(_):
        it[0] += 1
    z, info = cg(op, rhs, rtol=tol, atol=0., maxiter=3000, callback=count)
    assert info == 0
    assert np.max(abs(z.reshape(n,n)-z.reshape(n,n).T)) < 1.e-14
    resid = K(z)-rhs
    rel = np.linalg.norm(resid)/np.linalg.norm(rhs)
    G = row["G"]
    corr = 2*(z[flat]@rhs[flat])/G
    # For symmetric residual e, b^T K^-1 e = z^T e, where 0<=z<=1/4.
    safe = np.abs(resid).sum()/(4*G)
    assert corr > 0 and corr <= row["pair_upper"]+2e-11
    assert z.min() > -1e-8 and z.max() <= .25+1e-8
    x = row["local"]+corr
    row.update(pair=corr, F=1/3+x, scaled=x/G**3, scaled_local=row["local"]/G**3,
               scaled_log=x*log(L)**3, iter=it[0], residual=rel, indicator=safe)
    return row


def reflecting_dipole(d, L, kind):
    """Single-particle solve by a reflecting cosine transform, independent of sparse LU."""
    shape, bulk, pins, boundary, u, v = geometry(d, L, kind)
    # Pinned stars are symmetric, so all d noncorner contacts carry equal currents.
    n = L**d
    source = np.zeros(n)
    if kind == "d":
        source[pins[1:4]] = 1/d
        source[pins[5:8]] = -1/d
    else:
        source[pins] = [1., -1.]
    a = (2*np.sin(np.pi*np.arange(L)/(2*L)))**2
    lam = np.zeros(shape)
    for j in range(d):
        lam += a.reshape((1,)*j+(L,)+(1,)*(d-1-j))
    lam.flat[0] = 1
    potential = idctn(dctn(source.reshape(shape), type=2, norm="ortho")/lam,
                      type=2, norm="ortho").ravel()
    R = source@potential
    unit = abs(potential[u]-potential[v])
    assert abs(unit@unit-R) < 1e-9
    assert max(abs((potential[pins]-min(potential[pins]))/R-boundary)) < 2e-10
    return dict(kind=kind, L=L, R=R, fourth=np.sum(unit**4),
                near=np.sum(unit**(8/3)), forced=(2/3)*np.sum(unit**4)/R**3)


def exact_boxes():
    """Compare the matrix-free implementation with rational arithmetic on small boxes."""
    for kind in "ab":
        d, L = 2, 4
        shape, bulk, pins, boundary, u, v = geometry(d, L, kind)
        relabel = {j: i for i, j in enumerate([*bulk, *pins])}
        edges = [(relabel[x], relabel[y], F(1)) for x, y in zip(u, v)]
        oracle = evaluate(len(bulk), edges)
        numerical = pair(d, L, kind)
        for field, name in (("G", "conductance"), ("F", "F"), ("cap", "upper")):
            assert abs(numerical[field]-float(oracle[name])) < 2e-11


def main():
    exact_boxes()
    rows, one = [], []
    for kind in "abcd":
        d = 2 if kind in "ab" else 3
        sizes = [4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32] if d == 2 else list(range(4, 12))
        large = [48, 64, 96, 128, 256, 512, 1024] if d == 2 else [12, 16, 24, 32, 48, 64, 96]
        for L in sizes + large:
            fast = reflecting_dipole(d, L, kind)
            one.append(fast)
            if L in sizes:
                row = pair(d, L, kind)
                assert abs(fast["R"]-row["R"]) < 4e-10
                assert abs(fast["forced"]-row["local"]) < 1e-11
                assert row["indicator"] < 1e-8
                print(kind, L, "F=%.10f scaled=%.9f" % (row["F"], row["scaled"]), flush=True)
                rows.append(row)
    write("boxes.csv", rows)
    write("flows.csv", one)


if __name__ == "__main__":
    main()
