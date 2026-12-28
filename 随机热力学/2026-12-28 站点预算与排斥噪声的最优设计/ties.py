"""Verify strict splitting at collapsed path layers with rational arithmetic."""
from fractions import Fraction as Q
from itertools import accumulate, combinations, groupby, product
from finite import evaluate, layers, write


def check(r):
    h = list(accumulate(r, initial=Q(0)))
    n = len(r)-1
    sites = range(1, n+1)
    blocks = [list(b) for _,b in groupby(sites, h.__getitem__)]
    F, U, volt = evaluate(n, layers(h))
    assert h == volt
    # J[i,k] points from i+1 to i, with spectator k.
    pairs = list(combinations(sites,2))
    arcs = [(i,k) for i in range(n+1) for k in sites if k not in (i,i+1)]
    fixed = {(i,k):(U[i+1][k]-U[i][k])/r[i] for i,k in arcs if r[i]}
    A = sum(x**3 for x in r)/3 + sum(r[i]*v*v for (i,k),v in fixed.items())
    assert Q(1,3)+2*A == F
    assert all(U[i+1][k] == U[i][k] for i,k in arcs if not r[i])

    def fill(J):
        # Complete the remaining zero-cost currents by a spanning forest.
        pending = {(i,j):(r[i] if i+1 == j else Q(0)) for i,j in pairs}
        graph = {p:[] for p in pairs}
        for i,k in arcs:
            left,right = tuple(sorted((i,k))), tuple(sorted((i+1,k)))
            if (i,k) in J:
                if left in pending:
                    pending[left] += J[i,k]
                if right in pending:
                    pending[right] -= J[i,k]
            else:
                assert not r[i]
                graph[left].append((right,(i,k),-1))
                graph[right].append((left,(i,k),1))
                J[i,k] = Q(0)
        visited = set()
        for p in pairs:
            if p in visited:
                continue
            visited.add(p)
            seq = [p]
            edges = []
            for node in seq:
                for other,arc,sign in graph[node]:
                    if other not in visited:
                        visited.add(other)
                        seq.append(other)
                        edges.append((node,other,arc,sign))
            for node,other,arc,sign in reversed(edges):
                J[arc] = -sign*pending[other]
                pending[node] += pending[other]
            assert pending[p] == 0
        for i,j in pairs:
            div = sum(J.get((a-1,b),0)-J.get((a,b),0) for a,b in [(i,j),(j,i)])
            assert div == (r[i] if i+1 == j else 0)

    gaps = []
    for B in blocks:
        m = len(B)
        if m == 1:
            continue
        J = fixed.copy()
        p, q = B[0], B[-1]
        a, b = r[p-1], r[q]
        w = U[p][q]
        t = (w-U[p-1][q])/a
        assert t == (U[p][q+1]-w)/b
        L = {k:J.get((p-1,k),t-a) for k in sites if k not in B}
        R = {k:J.get((q,k),t+b) for k in sites if k not in B}
        for i in range(p,q):
            s = Q(i-p+1,m)
            for C in blocks:
                if C == B:
                    for k in C:
                        if k not in (i,i+1):
                            J[i,k] = t
                else:
                    v = sum((1-s)*L[k]+s*R[k] for k in C)/len(C)
                    for k in C:
                        J[i,k] = v
        fill(J)
        g = [x*x+2*U[i][i+1]+sum(J.get((i,k),0)**2 for k in sites)
             for i,x in enumerate(r)]
        base = 2*w+(m-2)*t*t
        assert g[p-1] == base+sum(v*v for v in L.values())+(p == 1)*(t-a)**2
        assert g[q] == base+sum(v*v for v in R.values())+(q == n)*(t+b)**2
        for i in range(p,q):
            s = Q(i-p+1,m)
            gap = (1-s)*g[p-1]+s*g[q]-g[i]
            assert gap > 0
            gaps.append(gap)
    return gaps


def main():
    rows = []
    for n in range(2,9):
        count, gaps = 0, []
        for pat in product([0,1],repeat=n-1):
            if all(pat):
                continue
            for weights in ([1]*(n+1), list(range(1,n+2))):
                raw = [v*b for v,b in zip(weights,(1,)+pat+(1,))]
                result = check([Q(x,sum(raw)) for x in raw])
                assert len(result) == pat.count(0)
                count += 1
                gaps.extend(result)
        rows.append(dict(n=n,cases=count,splits=len(gaps),min_improvement_slope=min(gaps)))
    write("ties.csv", rows)
    print("tied paths",sum(row["cases"] for row in rows),
          "strict directions",sum(row["splits"] for row in rows))


if __name__ == "__main__":
    main()
