"""Exact finite-state checks against a small-particle calculation.

Run with Python 3.12, without -O. The full generator below is built in
the original occupation basis. No rotation or harmonic tilt is used.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
from random import Random
from functools import lru_cache
import json
import sympy as sp
from sectors import evaluate, save, HERE, edges_of_path

ORDER = 8
SEED = 191887


def full(n, edges, a=Q(1), b=Q(0), kmax=ORDER):
    """Return cumulant rates up to kmax by ordinary tilted eigenvector recursion."""
    size = 1 << n
    A, B, C = [sp.zeros(size) for _ in range(3)]
    for x in range(size):
        for i, j, c in edges:
            atom = (x >> i) & 1
            if j < n:
                if atom == ((x >> j) & 1):
                    continue
                y, rate = x ^ (1 << i) ^ (1 << j), Q(c)
            else:
                rho = a if j == n else b
                y, rate = x ^ (1 << i), c*(1-rho if atom else rho)
                if j == n:
                    (C if atom else B)[y, x] += rate
            A[y, x] += rate
            A[x, x] -= rate
    # A acts on columns, B and C consist only of the counted off-diagonal entries.
    assert sp.ones(1, size)*A == sp.zeros(1, size)
    D = A.copy()
    D[-1, :] = sp.ones(1, size)
    inv = D.inv(method="DM")
    v = [inv[:, -1]]
    assert A*v[0] == sp.zeros(size, 1) and sum(v[0]) == 1
    rates = [0]
    for k in range(1, kmax+1):
        rhs = sp.zeros(size, 1)
        for j in range(1, k+1):
            term = (B+(-1)**j*C)*v[k-j]
            if j < k:
                term -= rates[j]*v[k-j]
            rhs += comb(k, j)*term
        rates.append(sum(rhs))
        if k == kmax:
            break
        rhs = rates[-1]*v[0]-rhs
        target = rhs.copy()
        target[-1] = 0
        v.append(inv*target)
        assert A*v[-1] == rhs and sum(v[-1]) == 0
    return [Q(y) for y in rates[1:]]


def power(x, y):
    d = len(x)
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(d)]


def compose(coeff, x):
    y = [Q(0)]*len(x)
    for v in reversed(coeff):
        y = power(y, x)
        y[0] += v
    return y


@lru_cache(None)
def omega(a, b, kmax):
    return tuple([Q(0)] + [(a*(1-b)+(-1)**k*b*(1-a))/factorial(k)
                            for k in range(1, kmax+1)])


def to_log(rate):
    # Convert the cumulant series to a Taylor polynomial about z=1.
    k = len(rate)
    f = [Q(0)]+[r/factorial(i) for i, r in enumerate(rate, 1)]
    return compose(f, [Q(0)]+[Q((-1)**(i+1), i) for i in range(1, k+1)])


def from_log(f, a=Q(1), b=Q(0)):
    y = compose(f, omega(a, b, len(f)-1))
    return [v*factorial(i) for i, v in enumerate(y) if i > 0]


def check_moments(f):
    moments = [k*(-1)**(k-1)*v/f[1] for k, v in enumerate(f) if k]
    updated = moments
    while updated:
        assert min(updated) >= 0
        updated = [x-y for x, y in zip(updated, updated[1:])]
    # The truncated Hausdorff conditions for moments through order seven.
    assert len(moments) == 8
    A = sp.Matrix(4, 4, lambda i, j: moments[int(i+j)])
    B = sp.Matrix(4, 4, lambda i, j: moments[int(i+j+1)])
    for M in (B, A-B):
        assert all(M[:k, :k].det() > 0 for k in range(1, 5))
    return moments


def universal(order):
    # (asinh sqrt(w))^2 at w=0.
    return [Q(0)] + [Q((-1)**(j-1)*4**j, 2*j*j*comb(2*j, j))
                     for j in range(1, order+1)]


def network_id(edges):
    return " ".join(f"{i}-{j}@{c}" for i, j, c in edges)


def connected(n, edges):
    s = {n}
    while True:
        u = s | {i for i, j, _ in edges if j in s} | {j for i, j, _ in edges if i in s}
        if u == s:
            return len(u) == n+2
        s = u


def cases():
    for n in range(1, 4):
        pairs = [(i, j, 1) for i, j in combinations(range(n+2), 2) if i < n]
        for k in range(n+1, len(pairs)+1):
            for edges in combinations(pairs, k):
                if connected(n, edges):
                    yield "binary", n, edges
    rng = Random(SEED)
    for n, r in [(2, 24), (3, 32), (4, 28), (5, 15), (6, 5)]:
        for _ in range(r):
            edges = []
            for j in range(1, n):
                edges.append((rng.randrange(j), j))
            edges.extend([(rng.randrange(n), n), (rng.randrange(n), n+1)])
            for i, j in combinations(range(n+2), 2):
                if i < n and (i, j) not in edges and rng.random() < .32:
                    edges.append((i, j))
            yield "weighted", n, [(i, j, Q(rng.randint(1, 8), rng.randint(1, 6)))
                                  for i, j in sorted(edges)]
    for n in range(1, 7):
        yield "chain", n, edges_of_path([Q(1)]*(n+1))


def run():
    target = from_log(universal(ORDER))
    assert target[:4] == [1, Q(1, 3), Q(1, 15), -Q(1, 105)]
    data, sectors, transformed, counts = [], [], [], {}
    for serial, (family, n, edges) in enumerate(cases()):
        counts[family] = counts.get(family, 0)+1
        part = evaluate(n, edges)
        rate = full(n, edges)
        G = rate[0]
        assert G == part["G"] and rate[1]/G == part["F"] and rate[2]/G == part["third"]
        f = to_log(rate)
        moments = check_moments(f)
        assert from_log(f) == rate
        if family == "chain" and n >= 3:
            assert rate[2]/G == Q((n+2)*(n+3), 15*(n+1)**2)
        row = dict(id=serial, family=family, n=n, edges=network_id(edges), G=G)
        row.update({f"c{k}": val/G for k, val in enumerate(rate, 1)})
        row.update({f"p{k}": val for k, val in enumerate(moments)})
        data.append(row)
        sectors.append(dict(id=serial, **part))
        if serial % 7 == 0 or family == "chain":
            for a, b in [(Q(3, 4), Q(1, 5)), (Q(2, 5), Q(2, 5)),
                         (Q(0), Q(1)), (Q(1, 2), Q(1, 2))]:
                direct = full(n, edges, a, b)
                assert from_log(f, a, b) == direct
                if a == b:
                    chi = a*(1-a)
                    assert all(r == 0 for r in direct[::2])
                    assert direct[1] == 2*chi*G
                    assert direct[3]/G == 2*chi*(1-4*chi)+12*chi**2*part["excess"]
                    if a == Q(1, 2):
                        assert direct[3]/G == Q(3, 4)*part["excess"]
                transformed.append(dict(id=serial, a=a, b=b, **{
                    f"c{k}": val/G for k, val in enumerate(direct, 1)}))
    save("finite.csv", data)
    save("sectors.csv", sectors)
    save("bias.csv", transformed)
    report = dict(seed=SEED, order=ORDER, networks=counts, full=len(data),
                  extra_density_checks=len(transformed), reference=list(map(str, target)),
                  min_slope=str(min(r["slope"] for r in sectors)),
                  max_slope=str(max(r["slope"] for r in sectors)))
    (HERE/"exact.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8", newline="\n")
    print(report)


if __name__ == "__main__":
    run()
