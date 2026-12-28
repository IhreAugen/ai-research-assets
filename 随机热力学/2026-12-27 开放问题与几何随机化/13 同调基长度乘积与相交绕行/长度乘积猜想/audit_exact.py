"""Finite arithmetic checks for bkp.tex. Python 3, standard library only.

Run with python -B audit_exact.py, without -O. Each enumerated multigraph is
tested with one deterministic pseudorandom assignment of lengths and costs.
The tests concern discrete steps only. They cannot verify an argument about
arbitrary Riemannian metrics or replace any proof in the manuscript.
"""
from collections import defaultdict, deque, Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from random import Random

rng = Random(13080058)


def det(mat):
    """Exact determinant via fraction-free elimination with row swaps."""
    a = [list(v) for v in mat]
    n = len(a)
    if not n:
        return 1
    old = sign = 1
    for j in range(n-1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            sign *= -1
        current = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                num = a[i][k] * current - a[i][j] * a[j][k]
                assert num % old == 0
                a[i][k] = num // old
        old = current
    return sign * a[-1][-1]


def chords(n, ed, live):
    """All nonforest edges, including loops and parallel copies."""
    z = list(range(n))
    out = []
    for e in sorted(live):
        a, b = ed[e]
        p, q = z[a], z[b]
        if p == q:
            out.append(e)
        else:
            z = [p if t == q else t for t in z]
    return out


def incidence(ed, live):
    out = defaultdict(list)
    for i in sorted(live):
        a, b = ed[i]
        out[a].append((b, i, 1))
        out[b].append((a, i, -1))
    return out


def suppress(ed, live):
    """Prune leaves, and extract all maximal degree-two chains."""
    while True:
        adj = incidence(ed, live)
        leaves = {v[0][1] for v in adj.values() if len(v) == 1}
        if not leaves:
            break
        live.difference_update(leaves)
    used = set()
    sed, chains = [], []

    def chain(a, edge):
        word = []
        v, e, s = edge
        while True:
            assert e not in used
            used.add(e)
            word.append((e, s))
            if v == a or len(adj[v]) != 2:
                break
            v, e, s = next(f for f in adj[v] if f[1] != e)
        sed.append((a, v))
        chains.append(word)
    for a, data in adj.items():
        if len(data) >= 3:
            for t in data:
                if t[1] not in used:
                    chain(a, t)
    for e in sorted(live - used):
        if e not in used:
            a, b = ed[e]
            chain(a, (b, e, 1))
            assert sed[-1][0] == sed[-1][1]
    assert used == live
    return sed, chains


def shortest(sed):
    adj = incidence(sed, range(len(sed)))
    options = []
    for m, (a, b) in enumerate(sed):
        queue = deque([b])
        parents = {b: None}
        while queue:
            u = queue.popleft()
            if u == a:
                t = [(m, 1)]
                while u != b:
                    u, e, s = parents[u]
                    t.append((e, s))
                options.append(t)
                break
            for v, e, s in adj[u]:
                if e != m and v not in parents:
                    parents[v] = (u, e, s)
                    queue.append(v)
    return min(options, key=len)


def chain_bound(r):
    """A loop for r=1, otherwise 2 ceil(log2 r) <= 2 log2(2r)."""
    return r if r <= 1 else 2 * (r - 1).bit_length()


def verify(n, ed, L, C, record=False):
    live = set(range(len(ed)))
    anchor = chords(n, ed, live)
    k = len(anchor)
    cycles = []
    marks = []
    charged = set()
    total = 0
    for r in range(k, 0, -1):
        sed, chains = suppress(ed, live)
        assert len(chords(n, ed, live)) == r == len(chords(n, sed, range(len(sed))))
        path = shortest(sed)
        a_r = chain_bound(r)
        assert len(path) <= a_r
        row = [0]*len(ed)
        divergence = [0]*n
        deg = [0]*n
        for m, o in path:
            for e, s in chains[m]:
                assert row[e] == 0
                row[e] = s*o
                x, y = ed[e]
                divergence[x] += row[e]
                divergence[y] -= row[e]
                deg[x] += 1
                deg[y] += 1
        assert not any(divergence)
        assert set(deg) <= {0, 2}
        index, _ = max(path, key=lambda v: sum(L[e] for e,s in chains[v[0]]))
        killed = {e for e,s in chains[index]}
        mark = min(killed, key=C.__getitem__)
        assert abs(row[mark]) == 1 and all(row[q] == 0 for q in marks)
        spent = C[mark] * sum(L[e] * abs(t) for e,t in enumerate(row))
        assert spent <= a_r * sum(L[e]*C[e] for e in killed)
        total += spent
        assert not (charged & killed)
        charged.update(killed)
        live.difference_update(killed)
        assert len(chords(n, ed, live)) == r-1
        marks.append(mark)
        cycles.append(row)
    assert total <= chain_bound(k)*sum(l*c for l,c in zip(L,C))
    if k:
        assert abs(det([[x[e] for e in marks] for x in cycles])) == 1
        assert abs(det([[x[e] for e in anchor] for x in cycles])) == 1
    return (cycles, marks) if record else k


def all_graphs():
    counts = Counter()
    for n in range(1, 5):
        possible = list(combinations_with_replacement(range(n), 2))
        for m in range(1, 8):
            for ed in combinations_with_replacement(possible, m):
                L = [1 << rng.randrange(21) for i in range(m)]
                C = [rng.randrange(8) for i in range(m)]
                counts[verify(n, ed, L, C)] += 1
    print("labeled multigraphs (aggregate), rank counts:", sum(counts.values()), sorted(counts.items()))
    rank_sum = 0
    for j in range(300):
        n = rng.randint(2,40)
        m = rng.randint(1, 55)
        ed = [(rng.randrange(n),rng.randrange(n)) for e in range(m)]
        L = [1 << rng.randrange(100) for e in range(m)]
        C = [rng.randrange(12) for e in range(m)]
        rank_sum += verify(n, ed, L, C)
    print("larger random multigraphs: 300, total rank", rank_sum)


def splits(A, k):
    return [((A>>(2*j))&1) - ((A>>(2*j+1))&1) for j in range(k)]


def laminar():
    for k in (1, 2, 3):
        count = Counter()
        all_independent = Counter()
        rows = {a: splits(a,k) for a in range(1<<(2*k))}
        for family in combinations(rows,k):
            d = abs(det([rows[a] for a in family]))
            if d:
                all_independent[d] += 1
            if not all((a&b) in (0,a,b) for a,b in combinations(family,2)):
                continue
            assert d in (0,1)
            count[d] += 1
        print("k =", k, "laminar |det| counts", sorted(count.items()),
              "arbitrary nonsingular |det| counts", sorted(all_independent.items()))
    assert det([[1,1,0],[0,1,1],[1,-1,1]]) == 3


def full_trees(leaves):
    """All unrooted trivalent trees on individually labeled leaves."""
    def extend(ed,j):
        if j == leaves:
            yield ed
        else:
            p = leaves+j-2
            for i,(a,b) in enumerate(ed):
                yield from extend(ed[:i]+ed[i+1:]+[(a,p),(p,b),(p,j)],j+1)
    yield from extend([(0,1)],2)


def paired_trees():
    for k in range(1,5):
        n = 4*k-2
        count = 0
        for T in full_trees(2*k):
            adj = incidence(T,range(len(T)))
            matrix = []
            for i,(a,b) in enumerate(T):
                seen = {b}
                q = [b]
                while q:
                    e = q.pop()
                    for f,j,s in adj[e]:
                        if j != i and f not in seen:
                            seen.add(f)
                            q.append(f)
                assert a not in seen
                matrix.append(splits(sum(1<<f for f in seen if f<2*k),k))
            matrix += [[int(i==j) for j in range(k)] for i in range(k)]
            ed = T+[(2*i,2*i+1) for i in range(k)]
            L = [rng.randrange(1,101) for e in ed]
            C = [rng.randrange(1,101) for e in ed]
            cycles, marks = verify(n,ed,L,C,record=True)
            assert len(cycles) == k
            assert abs(det([matrix[e] for e in marks])) == 1
            for row in cycles:
                for e,vec in enumerate(matrix):
                    assert row[e] == sum(x*y for x,y in zip(row[-k:],vec))
            count += 1
        print("paired trivalent trees, k =", k, "count", count)


def budgets():
    """Exact scalar comparisons in Sections 3--5.
    Normalize area to b, put u=l/b, v=q/b. The possible (u,v) satisfy
    u,v>=0 and u+v<=1. Affine inequalities are checked at all vertices.
    The proof supplies pi>3, coarea, the harmonic bound and Cauchy--Schwarz.
    """
    assert 2 * Q(3, 2) * 2 * 4 == 24 < 25 < 26
    for u, v in [(Q(0), Q(0)), (Q(0), Q(1)), (Q(1), Q(0))]:
        k = (1-u-v)/2  # k/b
        area = Q(21,20) * (1 + (2*k+4*u)/6)
        weight = Q(21,20) * (1 + (2*k+4*u)/4)
        assert 32*area <= 40 + 17*u
        assert weight <= Q(21,10)
        assert 26*weight+k <= Q(551,10) < 56
        assert 2*56 == 112 < 128
        assert 4*128*k <= 16**2*(1-u)
        assert 20-16*u > 0
        assert (40+17*u+v)+u+(20-16*u) == 60+2*u+v <= 62 < 64
    # (20-16u)^2 - 16^2(1-u) = (16u-12)^2, a polynomial identity.
    assert (20**2-16**2, -2*20*16+16**2, 16**2) == (12**2,-2*12*16,16**2)
    # Three terms of the positive series log(2) = 2 atanh(1/3).
    lo = 2*sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(3))
    assert 185*lo > 128
    print("area, weight, tree, graph, product, logarithm: exact comparisons passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please rerun without -O so Python checks assertions.")
    budgets()
    all_graphs()
    laminar()
    paired_trees()
