"""Exact rational coefficient tests plus high-precision entropy checks."""
from fractions import Fraction as F
from itertools import product
from math import prod
import json
import mpmath as mp
from formulae import HERE, table

mp.mp.dps = 80


def high(x):
    return mp.mpf(x.numerator)/x.denominator


def h(x):
    return -x*mp.log(x)-(1-x)*mp.log1p(-x)


def logit(x):
    return mp.log(x)-mp.log1p(-x)


def product_law(v):
    return {b: prod(p if x else 1-p for x, p in zip(b, v))
            for b in product([0, 1], repeat=len(v))}


def evolve(mu, move):
    op, i, j, s = move
    out = {b: (1-s)*p for b, p in mu.items()}
    for b, p in mu.items():
        c = list(b)
        if op == "swap":
            c[i], c[j] = b[j], b[i]
            out[tuple(c)] += s*p
        else:
            for val in (0, 1):
                c[i] = val
                out[tuple(c)] += s*(j if val else 1-j)*p
    assert sum(out.values()) == 1 and min(out.values()) > 0
    return out


def rank(mu, n):
    f = [F(0)]*(n+1)
    g = [[F(0)]*n for _ in range(n)]
    for b, weight in mu.items():
        k = sum(b)
        f[k] += weight
        for x, u in enumerate(b):
            if u:
                g[x][k-1] += weight
    return f, g


def probe(mu, n, x, r):
    """One infinitesimal refresh. Verify a polynomial identity over Q."""
    f, g = rank(mu, n)
    nxt = evolve(mu, ("reset", x, r, F(1)))
    f1, _ = rank(nxt, n)
    assert all(sum(line[j] for line in g) == (j+1)*f[j+1] for j in range(n))
    # f_new - f = (z-1)[r f - (1+r(z-1))g_x].
    t = [r*f[j]-(1-r)*g[x][j]-(r*g[x][j-1] if j else 0) for j in range(n)]
    assert r*f[n] == r*g[x][-1]
    assert [a-b for a, b in zip(f1, f)] == [a-b for a, b in zip([0]+t, t+[0])]
    m = sum(g[x])
    q = sum((j+1)*p for j, p in enumerate(g[x]))-m*sum(j*p for j, p in enumerate(f))
    shot = m+r-2*m*r
    dmean = sum(j*(a-b) for j, (a, b) in enumerate(zip(f1, f)))
    dvar = sum(j*j*(a-b) for j, (a, b) in enumerate(zip(f1, f)))
    dvar -= 2*dmean*sum(j*p for j, p in enumerate(f))
    assert dmean == r-m and dvar == shot-2*q
    return f, g, f1, m, q


def spectral(mu, n, x, r, label):
    f, g, f1, m, q = probe(mu, n, x, r)
    coeff = [high(c) for c in reversed(f)]
    roots = mp.polyroots(coeff, maxsteps=500, extraprec=300)
    assert all(mp.im(z) == 0 and z < 0 for z in roots)
    p = [1/(1-z) for z in roots]
    den = [mp.polyval(coeff, z, derivative=True)[1] for z in roots]
    assert all(v != 0 for v in den)  # simple roots by design
    lam = [[mp.polyval([high(c) for c in reversed(row)], z)/d
            for z, d in zip(roots, den)] for row in g]
    S = sum(map(h, p))
    H = -sum(high(v)*mp.log(high(v)) for v in mu.values())
    hgap = h(high(m))-sum(w*h(y) for w, y in zip(lam[x], p))
    sigma = sum(w*(y-high(r))*(logit(y)-logit(high(r))) for w, y in zip(lam[x], p))
    # Independent spectral derivative by implicit differentiation at the roots.
    dcoeff = [high(a-b) for a, b in zip(reversed(f1), reversed(f))]
    dp = [-y*y*mp.polyval(dcoeff, z)/d for z, d, y in zip(roots, den, p)]
    dS = -sum(logit(y)*v for y, v in zip(p, dp))
    errors = [abs(sum(row)-1) for row in lam]
    errors += [abs(sum(col)-1) for col in zip(*lam)]
    errors += [abs(high(m)-sum(w*y for w, y in zip(lam[x], p))),
               abs(high(q)-sum(w*y*(1-y) for w, y in zip(lam[x], p))),
               abs(dS-(high(m)-high(r))*logit(high(r))-sigma)]
    floor = min(min(row) for row in lam)
    assert max(errors) < mp.mpf("1e-65")
    assert min(floor, H-S-hgap, hgap, sigma) > -mp.mpf("1e-65")
    def val(x):
        return mp.nstr(0 if abs(x) < mp.mpf("1e-65") else x, 24)
    return dict(stage=label, n=n, probe=x, density=str(r), H=val(H), S=val(S),
                local_gap=val(hgap), gap=val(H-S), dS=val(dS), cost=val(sigma),
                min_weight=val(floor), max_error=mp.nstr(max(errors), 8))


def main():
    v = [F(1, 9), F(1, 4), F(2, 5), F(7, 12), F(5, 7), F(8, 9)]
    moves = [("swap", 0, 5, F(2, 7)), ("swap", 4, 2, F(1, 3)),
             ("swap", 1, 3, F(1, 4)), ("reset", 4, F(1, 8), F(3, 5)),
             ("swap", 3, 0, F(2, 5)), ("swap", 5, 4, F(1, 5)),
             ("reset", 0, F(6, 7), F(2, 3)), ("swap", 1, 2, F(3, 7)),
             ("reset", 1, F(4, 11), F(4, 7)), ("swap", 4, 3, F(3, 8)),
             ("reset", 2, F(5, 12), F(1, 3)), ("swap", 2, 5, F(1, 7))]
    mu = product_law(v)
    data, coef = [], []
    for j in range(len(moves)+1):
        if j:
            prev = rank(mu, len(v))[0]
            mu = evolve(mu, moves[j-1])
            if moves[j-1][0] == "swap":
                assert prev == rank(mu, len(v))[0]
        f, g = rank(mu, len(v))
        coef.append(dict(stage=j, f=f, g=g, law=list(mu.values())))
        for x in range(len(v)):
            data.append(spectral(mu, len(v), x, F(2*x+1, 13), j))
    table("spectral", data)
    (HERE/"rational.json").write_text(
        json.dumps(dict(initial=v, moves=moves, stages=coef), default=str,
                   separators=(",", ":"))+"\n", encoding="utf-8", newline="\n")
    print(len(data), "rational probes and spectral derivatives",
          max(float(row["max_error"]) for row in data))


if __name__ == "__main__":
    main()
