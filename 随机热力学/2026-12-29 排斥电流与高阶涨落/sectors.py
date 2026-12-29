"""Low-particle expansion on an open weighted exclusion graph.

Sites 0,...,n-1 are dynamic. Pins n,n+1 have values 1,0.
Edge triples (i,j,c) with i<j are summed once. No pin-to-pin edges.
Both exact and sparse solvers are included. Nothing runs on import.
"""
import os
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[key] = "1"
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import csv

HERE = Path(__file__).resolve().parent


def save(name, rows):
    with (HERE / name).open("w", encoding="utf8", newline="") as f:
        w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def edges_of_path(r):
    """Positive resistances in their order from the source to the drain."""
    n = len(r) - 1
    return [(0, n, 1/r[0])] + [(i-1, i, 1/r[i]) for i in range(1, n)] + [
        (n-1, n+1, 1/r[-1])]


def basis(n, k):
    return [sum(1 << i for i in p) for p in combinations(range(n), k)]


def exact_solve(rows, b):
    """Clear row denominators then do integer elimination with exact division."""
    from math import lcm
    d = len(rows)
    A = []
    for row, v in zip(rows, b, strict=True):
        vals = [Q(row.get(k, 0)) for k in range(d)] + [Q(v)]
        den = lcm(*(x.denominator for x in vals))
        A.append([int(x*den) for x in vals])
    prev = 1
    for j in range(d):
        pivot = A[j][j]
        assert pivot > 0
        for i in range(j+1, d):
            for k in range(j+1, d+1):
                x, rem = divmod(pivot*A[i][k] - A[i][j]*A[j][k], prev)
                assert rem == 0
                A[i][k] = x
        prev = pivot
    x = [Q(0)] * d
    for i in reversed(range(d)):
        x[i] = (Q(A[i][-1])-sum(A[i][k]*x[k] for k in range(i+1, d))) / A[i][i]
    return x


def solve_sector(n, adj, sector, b, exact, residual):
    if not sector:
        return []
    ix = {mask: j for j, mask in enumerate(sector)}
    rows = []
    for row, mask in enumerate(sector):
        terms = {row: 0}
        z = mask
        while z:
            bit = z & -z
            z ^= bit
            for j, c in adj[bit.bit_length()-1]:
                if mask & (1 << j):
                    continue
                terms[row] += c
                if j < n:
                    col = ix[mask ^ bit ^ (1 << j)]
                    terms[col] = terms.get(col, 0) - c
        rows.append(terms)
    if exact:
        x = exact_solve(rows, b)
        assert all(sum(v*x[j] for j, v in row.items()) == y
                   for y, row in zip(b, rows))
        residual.append(0)
    else:
        import numpy as np
        from scipy.sparse import csr_matrix
        from scipy.sparse.linalg import cg, LinearOperator
        ptr, val, col = [0], [], []
        for row in rows:
            col.extend(row)
            val.extend(row.values())
            ptr.append(len(col))
        K = csr_matrix((val, col, ptr), shape=(len(rows),)*2)
        inv = 1/K.diagonal()
        M = LinearOperator(K.shape, matvec=lambda v: inv*v, dtype=float)
        rhs = np.asarray(b, dtype=float)
        x, status = cg(K, rhs, rtol=5e-13, atol=0., M=M)
        assert status == 0
        res = np.linalg.norm(K@x-rhs) / max(1.e-300, np.linalg.norm(rhs))
        assert res < 2e-10
        residual.append(res)
    return x


def evaluate(n, edges, exact=True):
    """Returns normalized cumulants, the terms of the expansion, and residuals."""
    cast = Q if exact else float
    edges = [(i, j, cast(c)) for i, j, c in edges]
    assert all(0 <= i < j < n+2 and i < n and c > 0 for i, j, c in edges)
    adj = [[] for _ in range(n+2)]
    for i, j, c in edges:
        adj[i].append((j, c))
        adj[j].append((i, c))
    res = []
    def solve(k, rhs):
        masks = basis(n, k)
        x = solve_sector(n, adj, masks, [rhs.get(p, 0) for p in masks], exact, res)
        return dict(zip(masks, x))
    lhs = {1 << i: sum(c for j, c in adj[i] if j == n) for i in range(n)}
    one = solve(1, lhs)
    h = list(one.values()) + [cast(1), cast(0)]
    G = m4 = m6 = pair4 = lap = exchange = cast(0)
    s, w, terms = {}, {}, []
    two_thirds = cast(2)/3
    for i, j, c in edges:
        x, y = 1 << i, 1 << j
        d = h[i] - h[j]
        s2 = c*d*d
        G += s2
        m4 += s2*d*d
        m6 += s2*d**4
        if j < n:
            s[x+y] = s.get(x+y, 0) + s2
        # H_3 acting on the vacuum.
        w[x] = w.get(x, 0) - two_thirds*s2*d
        if j < n:
            w[y] = w.get(y, 0) + two_thirds*s2*d
        terms.append((x, y, c*d, s2, s2*d*d, j < n))
    assert G > 0
    u = solve(2, s)
    B = sum(u[p]*s[p] for p in s)
    for x, y, cd, s2, s4, bulk in terms:
        pair4 += s4*u.get(x+y, 0)
        if cd == 0:
            continue
        # <u,D u>, <u,YY u>, and -H_1 u. The linear single-flip
        # part sums to zero by harmonicity. Use A-X_i+X_j on each edge.
        for k in range(n):
            z = 1 << k
            if z == x or z == y:
                continue
            a, b = u[x+z], u.get(y+z, 0)
            lap += s2*(a-b)**2
            exchange += 2*s2*a*b
            if bulk:
                w[x+y+z] = w.get(x+y+z, 0) - 2*cd*(a-b)
        if bulk:
            w[x] = w.get(x, 0) - 2*cd*u[x+y]
            w[y] = w.get(y, 0) + 2*cd*u[x+y]
    def form(k):
        v = solve(k, w)
        return sum(v[p]*w.get(p, 0) for p in v)
    r1, r3 = form(1), form(3)
    eps = (two_thirds*m4 + 2*B)/G
    f = cast(1)/3 + eps
    a6 = (-cast(2)*m6/45 - two_thirds*pair4 + 2*lap + exchange + r1 + r3)/G
    c3 = f - cast(4)/15 - 6*a6
    return dict(G=G, m=m4/G, pairs=B/G, F=f, third=c3,
                excess=eps, slope=(c3-cast(1)/15)/eps, a6=a6,
                sixth=m6/G, pair4=pair4/G, lap=lap/G, exchange=exchange/G,
                one=r1/G, three=r3/G, residual=max(res))
