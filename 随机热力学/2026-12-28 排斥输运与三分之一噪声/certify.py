"""Exact tests for the exclusion-noise identities. Python standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import csv
import json
import random

HERE = Path(__file__).resolve().parent


def write(name, rows):
    with (HERE/name).open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def solve(A, b):
    """Exact Gauss--Jordan, for the small tests only."""
    a = [list(map(F, row))+[F(y)] for row, y in zip(A, b)]
    n = len(a)
    for i in range(n):
        p = next(j for j in range(i, n) if a[j][i])
        a[i], a[p] = a[p], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def matrix(n):
    return [[F(0)]*n for _ in range(n)]


def graph(n, edges):
    # Bulk sites 0,...,n-1. Reservoirs n (left) and n+1 (right).
    adj = [dict() for _ in range(n+2)]
    for i, j, c in edges:
        assert i != j and min(i, j) < n and c > 0
        adj[i][j] = adj[j][i] = adj[i].get(j, 0)+F(c)
    return adj


def laplace(n, adj):
    L = matrix(n)
    for i in range(n):
        L[i][i] = sum(adj[i].values())
        for j, c in adj[i].items():
            if j < n:
                L[i][j] = -c
    return solve(L, [adj[i].get(n, 0) for i in range(n)])+[F(1), F(0)]


def pair_system(n, adj, h):
    pairs = list(combinations(range(n), 2))
    index = {p: k for k, p in enumerate(pairs)}
    K = matrix(len(pairs))
    b, W, src, ratio = [], [], [], []
    for k, (i, j) in enumerate(pairs):
        for x, y in ((i, j), (j, i)):
            for z, c in adj[x].items():
                if z == y:
                    continue
                K[k][k] += c
                if z < n:
                    K[k][index[tuple(sorted((z, y)))]] -= c
        d = abs(h[i]-h[j])
        c = adj[i].get(j, 0)
        b.append(c*d*d)
        W.append(min(h[i], h[j])-h[i]*h[j])
        src.append(c*d*(1-d))
        ratio.append(d/(1-d) if c*d else F(0))
    KW = [sum(x*y for x, y in zip(row, W)) for row in K]
    assert all(x >= y for x, y in zip(KW, src))
    z = solve(K, b)
    assert all(t >= 0 for t in z)
    exact = sum(x*y for x, y in zip(z, b))
    upper = sum(x*y*r for x, y, r in zip(b, W, ratio))
    assert exact <= upper
    return exact, upper, pairs, z, K, b, W, KW, src, ratio


def saturates(n, adj, h):
    """Classify equality from the graph alone, before solving the covariance."""
    remaining = set(range(n))
    while remaining:
        v = remaining.pop()
        sub = {v}
        stack = [v]
        while stack:
            for j in adj[stack.pop()]:
                if j in remaining:
                    remaining.remove(j)
                    sub.add(j)
                    stack.append(j)
        order = sorted(sub, key=lambda x: h[x])
        if h[order[0]] == h[order[-1]]:
            continue
        steps = {h[y]-h[x] for x, y in zip(order, order[1:])}
        if len(steps) != 1:
            return False
        layer = [n+1]+order+[n]
        for k, i in enumerate(order, 1):
            if set(adj[i]) != {layer[k-1], layer[k+1]}:
                return False
    return True


def evaluate(n, edges, full=False):
    adj = graph(n, edges)
    h = laplace(n, adj)
    assert all(0 <= x <= 1 for x in h)
    G = sum(c*(1-h[i]) for i, c in adj[n].items())
    assert G > 0
    d = [abs(h[i]-h[j]) for i, j, c in edges]
    C = lambda s: sum(c*x**s for (_, _, c), x in zip(edges, d))
    assert C(2) == G
    exact, upper, pairs, z, K, b, W, KW, src, ratio = pair_system(n, adj, h)
    if full:
        # Verify the slack decomposition by solving the Green problem per active pair.
        active = [i for i, v in enumerate(b) if v]
        columns = {i: solve(K, [int(k == i) for k in range(len(b))]) for i in active}
        crossing = sum(b[i]*ratio[i]*sum(q*(w-s) for q, w, s in zip(columns[i], KW, src))
                       for i in active)
        spread = sum(src[i]*src[j]*columns[i][j]*(ratio[i]-ratio[j])**2
                     for i, j in combinations(active, 2))
        assert crossing >= 0 and spread >= 0 and crossing+spread == upper-exact
    cov = dict(zip(pairs, z))
    computed = sum(c*t*t*(h[i]+h[j]-2*h[i]*h[j]+2*cov.get(tuple(sorted((i, j))), 0))
                   for (i, j, c), t in zip(edges, d))/G
    floor = F(1, 3)+F(2, 3)*C(4)/G
    ceiling = floor+2*upper/G
    assert computed == floor+2*exact/G
    assert floor <= computed <= ceiling <= F(1, 3)+(C(3)/2+C(4)/6)/G <= 1
    assert (floor == computed) == (not any(b))
    assert (ceiling == computed) == saturates(n, adj, h)
    wkw = sum(x*y for x, y in zip(W, KW))
    trial = G/6-C(3)/2+C(4)/3
    assert trial == sum(x*y for x, y in zip(W, b))
    assert wkw <= G*sum(x*(1-x) for x in h)
    assert exact*wkw >= trial**2
    assert computed >= floor+8*(trial/G)**2/n
    return dict(n=n, conductance=G, third=C(3)/G, fourth=C(4)/G,
                local=floor, pair=2*exact/G, F=computed, upper=ceiling)


def full_count(n, edges, a=F(1), b=F(0)):
    """Different route. Differentiate the tilted generator of actual left jumps."""
    dim = 1 << n
    L, D, S = matrix(dim), matrix(dim), matrix(dim)
    for state in range(dim):
        for i, j, c in edges:
            if i >= n:
                i, j = j, i
            c = F(c)
            occ = (state >> i) & 1
            if j >= n:
                rho = a if j == n else b
                rate = c*(1-rho if occ else rho)
                target = state ^ (1 << i)
                jump = (1-2*occ) if j == n else 0
            else:
                if occ == (state >> j) & 1:
                    continue
                rate = c
                jump = 0
                target = state ^ (1 << i) ^ (1 << j)
            L[state][target] += rate
            L[state][state] -= rate
            D[state][target] += rate*jump
            S[state][target] += rate*jump*jump
    pi = solve(list(zip(*L))[1:]+[[1]*dim], [0]*(dim-1)+[1])
    j = list(map(sum, D))
    I = sum(x*y for x, y in zip(j, pi))
    # A reservoir-only component can make the empty configuration transient.
    # The rank-one gauge works even in this case.
    f = solve([[x+p for x, p in zip(row, pi)] for row in L], [I-t for t in j])
    V = sum(p*(sum(row)+2*sum(x*y for x, y in zip(d, f)))
            for p, row, d in zip(pi, S, D))
    return I, V


def compare_full(n, edges, item):
    for a, b in ((F(1), F(0)), (F(2, 3), F(1, 7)), (F(1, 5), F(4, 5)), (F(1, 3), F(1, 3))):
        I, V = full_count(n, edges, a, b)
        assert I == item["conductance"]*(a-b)
        assert V == item["conductance"]*(a*(1-a)+b*(1-b)+(a-b)**2*item["F"])


def path(n):
    return [(n, 0, 1)]+[(i, i+1, 1) for i in range(n-1)]+[(n-1, n+1, 1)]


def chain_test():
    rows = []
    for n in range(1, 13):
        row = evaluate(n, path(n), n <= 6)
        assert row["upper"] == row["F"]
        assert row["F"] == F(1, 3)+F(1, 3*(n+1))
        rows.append(row)
    write("chains.csv", rows)
    rows = []
    for g in [F(0), F(1, 50), F(1, 10), F(1, 2), F(1), F(2), F(5), F(10), F(50), F(500)]:
        edges = [(3, 0, 1), (0, 1, 1), (1, 4, 1), (0, 2, g)] if g else path(2)
        n = 3 if g else 2
        row = evaluate(n, edges, full=True)
        assert row["F"] == (9*g+8)/(3*(7*g+6))
        assert row["local"] == F(11, 27)
        assert full_count(n, edges) == (F(1, 3), row["F"]/3)
        rows.append(dict(rate=g, **row))
    write("pendant.csv", rows)


def connected(n, edges):
    seen = {n}
    for _ in range(n+1):
        for u, v, _ in edges:
            if u in seen or v in seen:
                seen.update([u, v])
    return len(seen) == n+2


def exhaustive():
    counts = []
    for n in range(1, 5):
        possible = [(i, j, 1) for i, j in combinations(range(n+2), 2) if i < n]
        total = low = high = direct = 0
        best = F(1)
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if (mask >> i) & 1]
            if not connected(n, edges):
                continue
            row = evaluate(n, edges, n <= 3)
            total += 1
            low += row["local"] == row["F"]
            high += row["upper"] == row["F"]
            if n <= 3:
                compare_full(n, edges, row)
                direct += 4
            best = min(best, row["F"])
        counts.append(dict(n=n, graphs=total, floor=low, ceiling=high, full=direct, min_F=best))
    write("unweighted.csv", counts)
    return counts


def arbitrary():
    rng = random.Random(120733)
    stats = []
    for n in range(2, 8):
        direct = equal = 0
        for i in range(32):
            extra = [e for e in combinations(range(n+2), 2) if e[0] < n and rng.random() < .25]
            edges = [(x, y, F(rng.randint(1, 7), rng.randint(1, 5))) for x, y, _ in path(n)]
            edges += [(x, y, rng.randint(1, 4)) for x, y in extra]
            row = evaluate(n, edges, i < 3)
            if n <= 4 or (n == 5 and i < 2):
                compare_full(n, edges, row)
                direct += 4
            k = rng.randrange(n)
            new = [(x if x < n else x+1, y if y < n else y+1, z) for x, y, z in edges]
            after = evaluate(n+1, new+[(k, n, F(4, 5))])
            assert row["local"] == after["local"] and row["conductance"] == after["conductance"]
            assert row["F"] >= after["F"]
            equal += row["F"] == after["F"]
        stats.append(dict(n=n, tests=32, full=direct, unchanged=equal))
    write("weighted.csv", stats)
    return stats


def main():
    chain_test()
    counts, stats = exhaustive(), arbitrary()
    report = dict(unweighted=sum(r["graphs"] for r in counts), weighted=sum(r["tests"] for r in stats),
                  full_counts=sum(r["full"] for r in counts+stats), random_seed=120733)
    print(report)
    (HERE/"rational.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
