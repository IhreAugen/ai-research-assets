"""Two pinned balls in a periodic box, using the Green function on the full torus.

The two balls are translates by L/2 along axis 0. The unknown source
strengths live on the inner boundary of just one ball. Transverse signed
permutations and axial reflection reduce the number of columns.
"""
from sectors import save
import numpy as np
from scipy.fft import irfftn
from scipy.linalg import solve
from math import pi, gamma
from itertools import product
import gc


def surface(d):
    return 2*pi**(d/2)/gamma(d/2)


def torus(d, L, r):
    assert L % 2 == 0 and 4*r+2 < L
    # -Delta symbol, zero mode omitted. The difference of translated
    # source and sink multiplies its reciprocal by 2 on odd modes.
    sym = np.zeros((L,)*(d-1)+(L//2+1,))
    for j in range(d):
        a = 4*np.sin(pi*np.arange(sym.shape[j])/L)**2
        sym += a.reshape((1,)*j+(-1,)+(1,)*(d-1-j))
    sym[0::2] = 0
    np.reciprocal(sym[1::2], out=sym[1::2])
    sym *= 2
    g = irfftn(sym, workers=1, overwrite_x=True)
    del sym
    # Check the actual stencil on one-dimensional slices through the poles.
    axes = [(slice(None),)+(0,)*(d-1), (0, slice(None))+(0,)*(d-2)]
    lap_error = 0.
    for sl in axes:
        v = 2*d*g[sl]
        for j in range(d):
            for sign in [-1, 1]:
                if sl[j] == 0:
                    temp = list(sl)
                    temp[j] = sign
                    v -= g[tuple(temp)]
                else:
                    v -= np.roll(g[sl], sign)
        v[0] -= 1
        if sl == axes[0]:
            v[L//2] += 1
        lap_error = max(lap_error, np.max(abs(v)))
    assert lap_error < 4e-14
    pts = np.array([x for x in product(range(-r, r+1), repeat=d)
                    if sum(u*u for u in x) <= r*r])
    radius2 = np.sum(pts*pts, axis=1)
    mask = radius2+1+2*np.max(abs(pts), axis=1) > r*r
    shell = pts[mask]
    key = np.column_stack([abs(shell[:, 0]), np.sort(abs(shell[:, 1:]), axis=1)])
    _, idx, orbit, count = np.unique(key, axis=0, return_index=True,
                                    return_inverse=True, return_counts=True)
    orbit = orbit.reshape(-1)
    def influence(query):
        out = np.empty((len(query), len(idx)))
        for j, x in enumerate(query):
            out[j] = np.bincount(orbit, weights=g[tuple((x-shell).T)],
                                 minlength=len(idx))
        return out
    K = influence(shell[idx])
    q = solve(K, np.full(len(idx), .5))
    assert min(q) > 0
    G = count @ q
    # Check unsymmetrized charges on representatives of shell and interior.
    test = pts[::max(1, len(pts)//240)]
    pin_error = np.max(abs(influence(test)@q-.5))
    assert pin_error < 5e-13
    # All gradients are harmonic off the two pin boundaries. Check drops
    # across the physical boundary edges at every orbit representative.
    x = shell[idx]
    near = (x[:, None, :]+np.vstack([np.eye(d, dtype=int),
                                     -np.eye(d, dtype=int)])[None, :, :])
    diff = .5-(influence(near.reshape(-1, d))@q).reshape(len(x), -1)
    flux_error = np.max(abs(diff.sum(axis=1)-q))
    assert flux_error < 5e-13 and np.min(diff) >= -5e-13
    lead = surface(d)*(d-2)*r**(d-2)/2
    return dict(dim=d, side=L, radius=r, shell=len(shell), orbits=len(q),
                conductance=G, leading=lead, ratio=G/lead,
                comparison=G/lead*(d-2)**2, drop=np.max(diff),
                pin_res=pin_error, flux_res=flux_error, stencil_res=lap_error)


def direct(d, L, r):
    """Separate finite-difference solve, with no orbit or Fourier reduction."""
    from scipy.sparse.linalg import cg, LinearOperator
    squared = [np.minimum(np.arange(L), L-np.arange(L))**2 for _ in range(d)]
    pin = sum(np.ix_(*squared)) <= r*r
    drain = np.roll(pin, L//2, axis=0)
    free = ~(pin | drain)
    source = pin.astype(float)

    def lap(v):
        out = (2*d)*v
        for axis in range(d):
            out -= np.roll(v, -1, axis=axis)
            out -= np.roll(v, 1, axis=axis)
        return out

    def embed(v):
        t = np.zeros_like(source)
        t[free] = v
        return t

    b = -lap(source)[free]
    A = LinearOperator((len(b),)*2, matvec=lambda v: lap(embed(v))[free], dtype=float)
    x, status = cg(A, b, x0=np.full_like(b, .5), rtol=2.e-13, atol=0.)
    assert not status
    u = source + embed(x)
    balance = lap(u)
    energy = sum(np.sum((np.roll(u, 1, axis=j)-u)**2) for j in range(d))
    return energy, balance[pin].sum(), -balance[drain].sum(), max(abs(balance[free]))


def run():
    rows = []
    # The largest two real arrays use about 0.41 GiB together.
    for d, L, radii in [(3, 40, [2, 4, 6]), (3, 96, [2, 4, 6, 8]),
                        (3, 192, [2, 4, 6, 8, 12]),
                        (4, 32, [2, 3, 4]), (4, 48, [2, 3, 4, 5, 6]),
                        (4, 72, [2, 3, 4, 5, 6, 7, 8])]:
        for r in radii:
            row = torus(d, L, r)
            rows.append(row)
            print(d, L, r, round(row["ratio"], 7), flush=True)
            gc.collect()
    save("balls.csv", rows)
    audit = []
    for d, L, r in [(3, 14, 2), (3, 20, 3), (4, 14, 2), (4, 18, 3)]:
        ref = torus(d, L, r)["conductance"]
        E, f1, f2, residual = direct(d, L, r)
        err = max(abs(v/ref-1) for v in (E, f1, f2))
        assert err < 5e-11 and residual < 2e-11
        audit.append(dict(dim=d, side=L, radius=r, shell_solve=ref, energy=E,
                          source=f1, drain=f2, rel_error=err, residual=residual))
    save("direct.csv", audit)


if __name__ == "__main__":
    run()
