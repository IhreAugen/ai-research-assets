"""Exact stationary-event checks. No third-party packages or random input."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import csv
from collections import defaultdict
import json
from pathlib import Path


def solve(A, B):
    """Gauss-Jordan on [A | B], using rational arithmetic."""
    n = len(A)
    M = [list(map(F, a+b)) for a, b in zip(A, B)]
    for i in range(n):
        j = next(j for j in range(i, n) if M[j][i])
        M[j], M[i] = M[i], M[j]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(n):
            if j != i and M[j][i]:
                M[j] = [x - M[j][i]*y for x, y in zip(M[j], M[i])]
    return [r[n:] for r in M]


def events(visible, hidden):
    """Edge (i,j,a,b) carries rates a forward and b backward. Row generator."""
    n = 1 + max(max(i, j) for i, j, _, _ in visible+hidden)
    Q = [[0]*n for _ in range(n)]
    for i, j, a, b in visible+hidden:
        assert a > 0 and b > 0 and i != j
        Q[i][i] -= a
        Q[j][j] -= b
        Q[i][j] += a
        Q[j][i] += b
    A = [list(row) for row in zip(*Q)]
    A[-1] = [1]*n
    pi = [r[0] for r in solve(A, [[0]]*(n-1)+[[1]])]
    assert sum(pi) == 1 and min(pi) > 0
    marks = [(s, t, w, z) for i, j, a, b in visible
             for s, t, w, z in ((i, j, a, 1), (j, i, b, -1))]
    flux = [pi[s]*w for s, t, w, z in marks]
    rho = [x/sum(flux) for x in flux]
    R = [[0]*len(marks) for _ in range(n)]
    for l, (s, t, w, z) in enumerate(marks):
        Q[s][t] -= w
        R[s][l] += w
    H = solve([[-x for x in row] for row in Q], R)
    P = [H[t] for s, t, w, z in marks]
    assert all(sum(row) == 1 and min(row) >= 0 for row in P)
    assert [sum(x*y for x, y in zip(rho, col)) for col in zip(*P)] == rho
    return rho, P


def law(rho, P, length):
    states = {(i, (-1)**i): x for i, x in enumerate(rho)}
    laws = []
    for _ in range(length):
        hist, nxt = defaultdict(F), defaultdict(F)
        for (i, j), x in states.items():
            hist[j] += x
            for k, w in enumerate(P[i]):
                if w:
                    nxt[k, j + (-1)**k] += x*w
        assert sum(hist.values()) == 1
        laws.append(hist)
        states = nxt
    return laws


def metrics(visible, hidden, length=7):
    rho, P = events(visible, hidden)
    laws = law(rho, P, length)
    p = laws[0][1]
    cov = laws[1][2]-p*p
    defect = laws[1][2]*(1-p)**2 - laws[1][-2]*p*p
    assert defect == (1-2*p)*cov
    bad = [(n, j, h[j]-h.get(-j, 0)*(p/(1-p))**j)
           for n, h in enumerate(laws, 1) for j in range(1, n+1)
           if h.get(j, 0) != h.get(-j, 0)*(p/(1-p))**j]
    return dict(p=p, C=cov, D=defect, first=bad[0] if bad else None,
                pmf=[dict(sorted(h.items())) for h in laws])


def twin(t):
    return [(0, 1, 3*t, t), (3, 0, 1, 3)], [
        (1, 2, 3, 1), (2, 0, 3, 1), (3, 4, 3, 1), (4, 0, 3, 1)]


def examples():
    ring = [(0, 1, 4, 1), (1, 2, 4, 1), (2, 0, 4, 1)]
    return {
        "cut": ([(0, 1, 4, 1), (0, 2, 1, 4)], [(1, 2, 4, 1)]),
        "two_ports": ([(0, 3, 2, 1), (4, 1, 1, 3)], ring),
        "twin": twin(1), "one_barrier": twin(2),
        "three_ports": ports(1, 1, 1, 1, (1, 1, 1), 2)
    }


def ports(a, b, c, h, back, j):
    v = [(0, 3, a, a), (4, 1, b, b), (2, 5, c, c)]
    ring = [(i, (i+1) % 3, w+j, w) for i, w in enumerate(back)]
    return v, ring+[(0, 6, 2*h, 2*h), (6, 3, 2*h, 2*h)]


def triple_check():
    """Compare seven-state exact paths with the independent 3x3 cofactor formula."""
    data = []
    for a, b, c, h in product((1, 3), repeat=4):
        for back, j in product(((1, 1, 1), (2, 4, 5), (5, 3, 2)), (0, 1, 2, 9)):
            v, z = ports(a, b, c, h, back, j)
            u = F(a*h, a+h)
            d = (a+u, b, c)
            out = [j+back[i]+back[i-1] for i in range(3)]
            tree = j*j+j*sum(back)+sum(back[i]*back[i-1] for i in range(3))
            det = d[0]*b*c+sum(out[i]*d[i-1]*d[i-2] for i in range(3))+sum(d)*tree
            pred = -u*b*c*j/(2*(a+b+c)*det)
            laws = metrics(v, z, 3)['pmf']
            assert laws[2][3]-laws[2][-3] == pred
            assert laws[2][1]-laws[2][-1] == -3*pred
            # Rational lower bound on log(1+j/w), hence on entropy per event.
            lower = sum(F(2*j, 2*w+j) for w in back)*F(j, 2*(a+b+c))
            assert lower >= 864*pred**2
            rev = [(s, t, y, x) for s, t, x, y in z]
            other = metrics(v, rev, 3)['pmf'][-1]
            assert all(other[-k] == p for k, p in laws[2].items())
            data.append([a, b, c, h, *back, j, pred, lower])
    with Path('ports.csv').open('w', newline='', encoding='ascii') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('a b c h v0 v1 v2 J Delta entropy_lower'.split())
        w.writerows(data)
    return len(data)


def small_graphs():
    """Labelled connected simple graphs on four vertices, two choices of relative sign."""
    vertices = tuple(range(4))
    all_edges = list(combinations(vertices, 2))
    cycles = []
    for size in (3, 4):
        for v in permutations(vertices, size):
            if v[0] == min(v) and v[1] < v[-1]:
                cycles.append(list(zip(v, v[1:]+v[:1])))
    rows = []
    for m in range(3, 7):
        for edges in combinations(all_edges, m):
            reached = {0}
            for _ in range(3):
                for i, j in edges:
                    if i in reached or j in reached:
                        reached.update((i, j))
            if len(reached) < 4:
                continue
            for pair in combinations(edges, 2):
                for sign in (1, -1):
                    s = {pair[0]: 1, pair[1]: sign}
                    for drive in (None, *edges):
                        # Single driven edge or equilibrium. Ratios are independent of barriers.
                        conflict = False
                        for cycle in cycles:
                            undirected = [tuple(sorted(x)) for x in cycle]
                            if drive in undirected and all(x in edges for x in undirected):
                                if sum(s.get((i, j), 0)-s.get((j, i), 0) for i, j in cycle):
                                    conflict = True
                        # Sample independent rational barriers at two settings.
                        mask = []
                        for barrier in ([1]*m, [2**i for i in range(m)]):
                            visible, hidden = [], []
                            for edge, t in zip(edges, barrier):
                                i, j = edge
                                x, y = t*(1+(drive == edge)), t
                                if s.get(edge) == -1:
                                    i, j, x, y = j, i, y, x
                                (visible if edge in s else hidden).append((i, j, x, y))
                            res = metrics(visible, hidden)
                            if not conflict:
                                assert res['p'] == F(1, 2) and res['first'] is None
                            mask.append(res['first'][0] if res['first'] else 0)
                        code = lambda e: ''.join(map(str, e)) if e else '-'
                        rows.append(['.'.join(map(code, edges)), *map(code, pair), sign,
                                     code(drive), int(conflict), *mask])
    with Path('graphs.csv').open('w', newline='', encoding='ascii') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('edges first second orientation driven conflict flat geometric'.split())
        w.writerows(rows)
    return dict(total=len(rows), robust=sum(not r[-3] for r in rows),
                conflict=sum(r[-3] for r in rows),
                missed_both=sum(r[-3] and not any(r[-2:]) for r in rows))


if __name__ == "__main__":
    report = {}
    for key, pair in examples().items():
        out = metrics(*pair, length=11)
        print(key, {k: v for k, v in out.items() if k != "pmf"})
        assert (out['first'][0] if out['first'] else 0) == {
            'one_barrier': 2, 'three_ports': 3}.get(key, 0)
        report[key] = dict(visible=pair[0], hidden=pair[1], **out)
    assert report['one_barrier']['p'] == F(119, 220)
    assert report['three_ports']['first'][2] == F(1, 126)
    report['triple_tests'] = triple_check()
    report['graph_tests'] = small_graphs()
    print(report['triple_tests'], report['graph_tests'])
    with Path('sweep.csv').open('w', encoding='ascii', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['t', 'p', 'C', 'D'])
        for i in range(1, 161):
            t = F(i, 20)
            r = metrics(*twin(t), length=2)
            H = 6*t**2+11*t+9
            B = 468*t**5+519*t**4+1222*t**3+754*t**2+954*t+243
            assert 1-2*r['p'] == -9*(t-1)/(2*H)
            assert r['C'] == -3*(4*t+9)*B/(16*H**2*(39*t**2+131*t+90))
            w.writerow([t, r['p'], r['C'], r['D']])
    Path('checks.json').write_text(json.dumps(report, default=str, indent=2)+'\n',
                                   encoding='ascii', newline='\n')
