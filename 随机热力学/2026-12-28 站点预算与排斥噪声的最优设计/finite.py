"""Exact tests of the path comparison and finite design problem. Standard library only."""
import csv
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import random

HERE = Path(__file__).resolve().parent


def write(name, rows):
    with (HERE/name).open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def zeros(n):
    return [[Q(0)]*n for _ in range(n)]


def solve(L, b):
    """Elimination with exact fractions on the small positive definite systems."""
    n = len(b)
    M = [list(map(Q, row))+[Q(t)] for row, t in zip(L, b)]
    for i in range(n):
        assert M[i][i] > 0
        for j in range(i+1, n):
            if M[j][i]:
                fac = M[j][i]/M[i][i]
                for k in range(i, n+1):
                    M[j][k] -= fac*M[i][k]
    x = [Q(0)]*n
    for i in range(n-1, -1, -1):
        x[i] = (M[i][n]-sum(M[i][j]*x[j] for j in range(i+1, n)))/M[i][i]
    return x


def voltage(n, edges):
    # Pins 0 and n+1 have fixed densities 0 and 1.
    L = zeros(n)
    b = [Q(0)]*n
    for i, j, c in edges:
        assert 0 <= i < j <= n+1 and j-i <= n and c > 0
        for a, v in ((i, j), (j, i)):
            if 1 <= a <= n:
                L[a-1][a-1] += c
                if 1 <= v <= n:
                    L[a-1][v-1] -= c
                if v == n+1:
                    b[a-1] += c
    h = [Q(0)]+solve(L, b)+[Q(1)]
    G = sum(c*(h[i]-h[j])**2 for i, j, c in edges)
    assert G > 0 and min(h) == 0 and max(h) == 1
    return h, G


def evaluate(n, edges):
    edges = [(i, j, Q(c)) for i, j, c in edges]
    h, G = voltage(n, edges)
    pairs = list(combinations(range(1, n+1), 2))
    index = {p: i for i, p in enumerate(pairs)}
    K, s = zeros(len(pairs)), [Q(0)]*len(pairs)
    local = Q(0)
    for i, j, c in edges:
        d = abs(h[j]-h[i])
        local += c*d**4/3
        if (i, j) in index:
            s[index[i, j]] += c*d**2
        for k in range(1, n+1):
            if k in (i, j):
                continue
            a = index.get(tuple(sorted((i, k))))
            b = index.get(tuple(sorted((j, k))))
            if a is not None:
                K[a][a] += c
            if b is not None:
                K[b][b] += c
            if a is not None and b is not None:
                K[b][a] -= c
                K[a][b] -= c
    u = solve(K, s)
    assert all(x >= 0 for x in u)
    U = zeros(n+2)
    for (i, j), x in zip(pairs, u):
        U[i][j] = U[j][i] = x
    A = (local+sum(t*x for t, x in zip(s, u)))/G
    return Q(1, 3)+2*A, U, h


def path(r):
    assert sum(r) == 1 and min(r) > 0
    return [(i, i+1, 1/Q(w)) for i, w in enumerate(r)]


def layers(h):
    """All neighbors in consecutive nonempty voltage levels are connected equally."""
    n = len(h)-2
    assert 0 == h[0] < h[-1] == 1 and h == sorted(h)
    X = sorted(set(h))
    if len(X) == 2:
        raise ValueError("no conducting bulk site")
    group = {Q(0): [0], Q(1): [n+1]}
    edges = []
    for j in range(1, n+1):
        if h[j] == 0:
            edges.append((0, j, Q(1)))
        elif h[j] == 1:
            edges.append((j, n+1, Q(1)))
        else:
            group.setdefault(h[j], []).append(j)
    for a, b in zip(X, X[1:]):
        rate = 1/((b-a)*len(group[a])*len(group[b]))
        edges.extend((i, j, rate) for i in group[a] for j in group[b])
    return edges


def split_test(n, h, U):
    def L(i, j):
        d = h[j]-h[i]
        cost = sum((U[i][k]-U[j][k])**2 for k in range(1, n+1) if k not in (i, j))
        return d**3/3+2*d*U[i][j]-cost/d
    for i, m, j in combinations(range(n+2), 3):
        a, b = h[m]-h[i], h[j]-h[m]
        d = a+b
        if not a*b:
            continue
        square = (U[i][j]-(a*U[i][m]+b*U[m][j])/d+a*b)**2
        others = sum((U[m][k]-(b*U[i][k]+a*U[j][k])/d)**2
                     for k in range(1, n+1) if k not in (i, m, j))
        gap = L(i,j)-L(i,m)-L(m,j)
        assert gap == d*(square+others)/(a*b) and gap >= 0


def stream_cost(r):
    """Independent minimum of the triangular flow functional at positive r."""
    n = len(r)-1
    h = [Q(0)]
    for x in r:
        h.append(h[-1]+x)
    assert h[-1] == 1 and min(r) > 0
    fixed = {(i, i+1): h[i+1] for i in range(n)}
    interior = [p for p in combinations(range(n+1), 2) if p not in fixed]
    idx = {p: i for i, p in enumerate(interior)}
    bonds = []
    for i, x in enumerate(r):
        bonds += [((i, j), (i, j+1), x) for j in range(i+1, n)]
        bonds += [((j, i), (j+1, i), x) for j in range(i-1)]
    T, b = zeros(len(idx)), [Q(0)]*len(idx)
    for u, v, w in bonds:
        for a, z in ((u, v), (v, u)):
            if a in idx:
                T[idx[a]][idx[a]] += w
                if z in idx:
                    T[idx[a]][idx[z]] -= w
                else:
                    b[idx[a]] += w*fixed[z]
    psi = {**fixed, **dict(zip(interior, solve(T, b)))}
    assert all(0 <= x <= 1 for x in psi.values())
    A = sum(x**3 for x in r)/3+sum(w*(psi[u]-psi[v])**2 for u, v, w in bonds)
    return Q(1,3)+2*A


def compare(n, edges, detail=False):
    F, U, h = evaluate(n, edges)
    order = sorted(range(n+2), key=lambda x: (h[x], x))
    hs = [h[i] for i in order]
    L, Um, test = evaluate(n, layers(hs))
    assert test == hs
    assert F >= L
    distinct = len(set(hs)) == n+2
    if distinct:
        line = {tuple(sorted(pair)) for pair in zip(order, order[1:])}
        assert (F == L) == all((i, j) in line for i, j, c in edges)
    if detail:
        split_test(n, hs, [[U[i][j] for j in order] for i in order])
        if distinct:
            split_test(n, hs, Um)
            assert stream_cost([y-x for x, y in zip(hs, hs[1:])]) == L
    return (int(distinct), int(F == L), int(distinct and F == L), F-L)


def connected(n, edges):
    known = {0}
    for _ in range(n+1):
        for i, j, _ in edges:
            if i in known or j in known:
                known.update([i, j])
    return len(known) == n+2


def examples():
    for x in (Q(3,8), Q(1,4), Q(1,5)):
        r = [x, 1-2*x, x]
        assert evaluate(2, path(r))[0] == Q(1,3)+2*(sum(t**3 for t in r)/3+x*r[1]**2/2)
    r = [Q(3,8), Q(1,4), Q(3,8)]
    assert stream_cost(r) == Q(7,16)
    # A bypass redistributes unit current without changing any voltage.
    rows = []
    for t in (Q(0), Q(1,8), Q(1,4), Q(1,2), Q(3,4), Q(7,8), Q(15,16)):
        edges = [(1,2,3*(1-t)), (0,1,3*(1-t)), (2,3,3), (0,2,3*t/2)]
        edges = [e for e in edges if e[-1]]
        F, U, h = evaluate(2, edges)
        assert h[1:3] == [Q(1,3),Q(2,3)]
        assert voltage(2, edges)[1] == 1
        assert F == Q(4,9)+t/(3*(4-t))
        rows.append(dict(fraction=t, F=F, difference=F-Q(4,9)))
    write("bypass.csv", rows)
    # Exact first variations at the homogeneous chain.
    for n in range(1,11):
        N = n+1
        F,U,_ = evaluate(n,path([Q(1,N)]*N))
        assert F == Q(1,3)+Q(1,3*N)
        assert all(U[i][j] == Q(i*(N-j),n*N*N)
                   for i,j in combinations(range(N+1),2))
        g = [Q(1,N*N)+2*U[i][i+1]+sum((N*(U[i+1][k]-U[i][k]))**2
             for k in range(1,N) if k not in (i,i+1)) for i in range(N)]
        assert all(v-g[0] == Q(i*(n-i),n*n*N) for i,v in enumerate(g))


def main():
    examples()
    rng = random.Random(68423)
    summary = []
    for n in range(1, 9):
        universe = [(i,j,1) for i,j in combinations(range(n+2),2) if j-i <= n]
        jobs = []
        if n <= 4:
            graphs = []
            for mask in range(1 << len(universe)):
                edges = [e for k,e in enumerate(universe) if mask >> k & 1]
                if connected(n,edges):
                    graphs.append(edges)
            jobs.append(("unit",graphs))
        if n >= 2:
            graphs = []
            for _ in range(20):
                edges = [(i,j,Q(rng.randint(1,7),rng.randint(1,5)))
                         for i,j,_ in universe if j-i == 1 or rng.random()<.22]
                graphs.append(edges)
            jobs.append(("weighted",graphs))
        for tag, graphs in jobs:
            rows = [compare(n,e,n <= 3 or (tag == "weighted" and j < 3))
                    for j,e in enumerate(graphs)]
            positive = [x[3] for x in rows if x[3] > 0]
            item = dict(n=n, kind=tag, graphs=len(rows), distinct=sum(x[0] for x in rows),
                        equality=sum(x[1] for x in rows), distinct_equality=sum(x[2] for x in rows),
                        min_strict_gap=min(positive, default=""))
            summary.append(item)
            print(item, flush=True)
    write("comparison.csv", summary)


if __name__ == "__main__":
    main()
