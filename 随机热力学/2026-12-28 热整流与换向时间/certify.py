"""Rational audit of the two-bath model, independent of NumPy and SciPy."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv
import json

HERE = Path(__file__).resolve().parent


def writer(name, rows):
    with (HERE / (name + ".csv")).open("w", newline="", encoding="utf-8") as file:
        out = csv.DictWriter(file, fieldnames=list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def decorated(n):
    """Each unlabeled rooted tree with binary colors on its edges, exactly once."""
    if n == 0:
        return [()]
    forests = [[()]] + [[] for _ in range(n)]
    pool = []
    for size in range(1, n + 1):
        for tree in forests[size - 1]:
            for sign in (-1, 1):
                pool.append((size, (sign, tree)))

        def collect(left, start, parts):
            if not left:
                forests[size].append(parts)
                return
            for i in range(start, len(pool)):
                cost, part = pool[i]
                if cost > left:
                    break
                collect(left - cost, i, parts + (part,))

        collect(size, 0, ())
    return forests[n]


def brute(tree, a, b):
    """A sign +1 denotes a left-bath edge. The starting vertex has low energy."""
    stack = [(tree, 0, F(1), F(1))]
    zp = zm = (a+b)/2
    while stack:
        children, level, wp, wm = stack.pop()
        zp += wp
        zm += wm
        for sign, child in children:
            p, m = (a, b) if sign == 1 else (b, a)
            if level % 2:
                p, m = 1/p, 1/m
            stack.append((child, level+1, wp*p, wm*m))
    return zp, zm


def broom(n, a, b):
    """Exact fixed-size envelope for the ratio. Also return both normalizers."""
    q = b/a
    zp = zm = 1+(a+b)/2
    rows = []
    for d in range(1, n+1):
        k, odd = divmod(d, 2)
        wp = q**k*(b if odd else 1)
        wm = q**(-k)*(a if odd else 1)
        s = n-d+1
        p, m = zp+s*wp, zm+s*wm
        rows.append((m/p, d, s, p, m))
        zp += wp
        zm += wm
    return max(rows)


def ladder(m, a, b):
    c = (a+b)/2
    q = b/a
    g = (1+b)*(1-q**m)/(1-q) + q**m
    return c+g, c+g/q**m


def solve(matrix, rhs):
    n = len(rhs)
    t = [list(map(F, row))+[F(value)] for row, value in zip(matrix, rhs)]
    for j in range(n):
        i = next(i for i in range(j, n) if t[i][j])
        t[i], t[j] = t[j], t[i]
        t[j] = [x/t[j][j] for x in t[j]]
        for i in range(n):
            if i != j and t[i][j]:
                t[i] = [x-t[i][j]*y for x, y in zip(t[i], t[j])]
    return [row[-1] for row in t]


def matvec(rows, col):
    return [sum(x*y for x, y in zip(row, col)) for row in rows]


def zero(n):
    return [[F(0)]*n for _ in range(n)]


def audit_path(m, a, b, h):
    """Order A, 1,...,2m,B. Check both full generators, Poisson area and drift."""
    n = 2*m+2
    v = (a-b)/(2+a+b)
    z = (a+b)/2+(1+b)*a/(a-b)
    laws, times = [], []
    for l, r in ((a, b), (b, a)):
        Q = zero(n)
        core, side = [F(0)]*n, [F(0)]*n

        def edge(i, j, rate, jump, meter):
            Q[i][j] += rate
            Q[i][i] -= rate
            meter[i] += rate*jump

        for sign, rate in ((1, l), (-1, r)):
            edge(0, -1, rate, F(sign, 2), core)
            edge(-1, 0, F(1), -F(sign, 2), core)
        for d in range(1, 2*m+1):
            edge(d-1, d, h*(r if d % 2 else 1), -F(1, 2), side)
            edge(d, d-1, h*(1 if d % 2 else l), F(1, 2), side)
        pi = solve([list(col) for col in zip(*Q)][1:]+[[1]*n], [0]*(n-1)+[1])
        assert min(pi) > 0 and sum(pi) == 1
        assert sum(x*y for x, y in zip(side, pi)) == 0
        assert sum(x*y for x, y in zip(core, pi)) == pi[0]*(l-r)/2
        assert 1/pi[0] == ladder(m, a, b)[int(l == b)]
        laws.append(pi)
        if l == a:
            q_on, j_side = Q, side
            corrector = [F(i % 2)*v/2 for i in range(n-1)]+[h*v/2]
            for i, term in enumerate(matvec(Q, corrector)):
                drift = h*v+((a-b)/2-h*v*z)*(i == 0)+h*b*(1+v)/2*(i == 2*m)
                assert core[i]+side[i] == term+drift
            K = [[-x for x in row[1:]] for row in Q[1:]]
            mean = solve(K, [1]*(n-1))
            second = solve(K, [2*x for x in mean])
            times = [F(0)]+mean
            assert min(s-x*x for s, x in zip(second, mean)) > 0
            occupation = solve(K, [int(i == 2*m) for i in range(1, n)])
            assert occupation[2*m-1] == 2*(1-(b/a)**m)/(h*(a-b))
    pp, pm = laws
    # Integrated row law u solves u Q = pi+ - pi-, u 1 = 0.
    row = solve([list(col) for col in zip(*q_on)][1:]+[[1]*n],
                [x-y for x, y in zip(pp, pm)][1:]+[0])
    area = sum(x*y for x, y in zip(row, j_side))
    distance = sum(F(d, 2)*(pm[d]-pp[d]) for d in range(1, 2*m+1))
    assert area == distance
    return dict(m=m, a=a, b=b, h=h, ratio=pp[0]/pm[0], on=(a-b)*pp[0]/2,
                off=(a-b)*pm[0]/2, side_area=area, start_time=sum(x*y for x, y in zip(pm, times)),
                far_time=times[2*m], far_variance=second[2*m-1]-times[2*m]**2,
                core_deficit=-(a-b)*row[0]/2, balance_h=(1+(a+b)/2)/z)


def continuant(alpha, beta, s):
    """Det(sI-Q) for the killed birth-death generator ordered root to tip."""
    p, u = F(1), F(0)
    for i, (back, out) in enumerate(zip(alpha, beta)):
        p, u = (s+back+out)*p - (back*beta[i-1]*u if i else 0), p
    return p


def audit_passage():
    # Exact Laplace comparisons for short paths with nonuniform clocks.
    count = 0
    a, b = F(3, 5), F(3, 20)
    for n in range(1, 6):
        for s in (F(1, 83), F(2, 3), F(11)):
            aa = [F(1) if i % 2 == 0 else a for i in range(n)]
            bb = [b if i % 2 == 0 else F(1) for i in range(n)]
            bound = continuant(aa, bb[1:]+[0], 0)/continuant(aa, bb[1:]+[0], s)
            for design in product(range(4), repeat=n):
                back, out = [], []
                for i, code in enumerate(design):
                    g = F(1) if code < 2 else F(1, 4)
                    up = a if code % 2 else b
                    back.append(g*(up if i % 2 else 1))
                    out.append(g*(1 if i % 2 else up))
                out = out[1:]+[F(0)]
                f = total = F(1)
                for i in reversed(range(n)):
                    f = back[i]/(s+back[i]+out[i]*(1-f))
                    total *= f
                det = continuant(back, out, 0)/continuant(back, out, s)
                assert total == det <= bound
                count += 1
    return count


def run():
    pairs = [(F(3, 5), F(3, 20)), (F(4, 5), F(3, 5)), (F(1, 3), F(1, 17))]
    rows, all_trees = [], 0
    for n in range(1, 8):
        forest = decorated(n)
        assert len(set(forest)) == len(forest)
        all_trees += len(forest)
        for a, b in pairs:
            observed = max(m/p for p, m in (brute(tree, a, b) for tree in forest))
            predicted, d, s, p, r = broom(n, a, b)
            assert predicted == observed
            rows.append(dict(n=n, a=a, b=b, decorated=len(forest), max_ratio=observed,
                             depth=d, end_leaves=s, Z_on=p, Z_off=r))
    writer("exact_trees", rows)
    paths = []
    for a, b in pairs:
        for m in (1, 2, 3, 5, 9):
            z = (a+b)/2+(1+b)*a/(a-b)
            cases = [audit_path(m, a, b, h) for h in (F(1), F(1, 3), (1+(a+b)/2)/z)]
            assert len({x["side_area"] for x in cases}) == 1
            paths.extend(cases)
    writer("exact_switch", paths)
    stats = dict(distinct_colored_rooted_trees=all_trees, parameter_pairs=len(pairs),
                 tree_cases=all_trees*len(pairs), path_drifts=len(paths),
                 laplace_cases=audit_passage(), arithmetic="fractions.Fraction")
    (HERE / "rational.json").write_text(json.dumps(stats, indent=2)+"\n", encoding="utf8", newline="\n")
    print(stats)


if __name__ == "__main__":
    run()
