"""Rebuild the exact and floating checks. All graph experiments are deterministic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import csv
import json
import math
import sys
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import brentq
import scipy
import certify as c

OUT = c.OUT


def spectral(r, links, conductance):
    pi, h, w = (np.array(a, float) for a in c.shifts(r))
    n = len(pi)
    D = np.eye(n)
    L = sum((a*np.outer(D[i]-D[j], D[i]-D[j]) for a, (i, j) in zip(conductance, links)),
            start=np.zeros((n, n)))
    lam, v = eigh(L, np.diag(pi), driver="gvd")
    assert abs(lam[0]) < 1e-9 and lam[1] > 0
    if v[0, 1] > 0:
        v[:, 1] *= -1
    return pi, h, w, L, lam[1:], v[:, 1:]


def load_table(stem):
    with (OUT / (stem + ".csv")).open(encoding="utf-8") as file:
        return list(csv.DictReader(file))


def path_dynamics():
    links = ((0, 1), (1, 2), (2, 3))
    summary, traces, rates, passages = [], [], [], []
    for design in load_table("prescriptions"):
        delta = F(design["delta"])
        conductance = np.array([float(F(design[k])) for k in ("c1", "c2", "c3")])
        p, h, w, L, lam, v = spectral(c.PATHS[1], links, conductance)
        assert abs(lam[0]-1) < 1e-9 and abs(h@v[:, 0]) < 1e-10
        assert abs(w@v[:, 0]) > 0.01 and lam[1] >= float(F(design["lower3"]))-1e-8
        rates.append(dict(delta=float(delta), rate2=lam[0], rate3=lam[1], rate4=lam[2],
                          lower3=float(F(design["lower3"])), hot=float(h@v[:, 0]),
                          warm=float(w@v[:, 0])))
    for row in load_table("orders"):
        if int(row["cancellation"]):
            r = tuple(map(int, row["order"].split()))
            conductance = [float(F(row[x])) for x in ("c1", "c2", "c3")]
            p, h, w, L, lam, v = spectral(r, links, conductance)
            assert abs(lam[0]-1) < 1e-10
            assert abs(h@v[:, 0]) < 1e-10 and abs(w@v[:, 0]) > 1e-7
    # Independent evolution by matrix exponential in the original basis.
    for tag, r in zip(("A", "B"), c.PATHS):
        for R in (1, 10, 100, 1000):
            for j, (c1, b, c3) in enumerate(product((1, 2), (0.0005, 0.001), (1, 2))):
                coeff = (c1, b/R, c3)
                p, h, w, L, lam, v = spectral(r, links, coeff)
                heat = lambda x, t: (p*v.T).T @ (np.exp(-lam*t)*(x@v))
                dense = lambda x, t: expm(-t*(L/p[None, :]))@x
                hot, warm = heat(h, 1), heat(w, R)
                e = max(np.linalg.norm(hot-dense(h, 1), 1),
                        np.linalg.norm(warm-dense(w, R), 1))
                dh, dw = np.linalg.norm(hot, 1)/2, np.linalg.norm(warm, 1)/2
                box = c.interval_design(r, R)
                assert e < 1e-8
                assert dh < float(box["upper_h"]) and dw > float(box["lower_w"])
                summary.append(dict(path=tag, R=R, c1=c1, c2=b/R, c3=c3, D_hot=dh,
                                    D_warm=dw, l1_residual=e))
                if j == 0 and R == 100:
                    for name, x in (("hot", h), ("warm", w)):
                        fn = lambda z: np.linalg.norm(heat(x, z), 1)/2-1/200
                        tau = brentq(fn, 0.0, 1e6)
                        assert abs(fn(tau)) < 1e-11
                        passages.append(dict(path=tag, sample=name, c1=c1, c2=b/R, c3=c3,
                                             q=1/200, arrival=tau, residual=fn(tau)))
                    for t in np.geomspace(1e-4, 1e6, 401):
                        traces.append(dict(path=tag, t=t, c1=c1, c2=b/R, c3=c3,
                                           D_hot=np.linalg.norm(heat(h, t), 1)/2,
                                           D_warm=np.linalg.norm(heat(w, t), 1)/2))
    c.dump("spectrum", rates)
    c.dump("box_corners", summary)
    c.dump("cooling", traces)
    c.dump("thresholds", passages)
    return dict(corner_count=len(summary), max_l1_residual=max(a["l1_residual"] for a in summary),
                max_abs_projected_hot=max(abs(a["hot"]) for a in rates),
                max_abs_rate2_error=max(abs(a["rate2"]-1) for a in rates))


def submasks(S):
    i = (S-1) & S
    while i:
        yield i
        i = (i-1) & S


def connected_masks(n, links):
    nb = [0]*n
    for i, j in links:
        nb[i] |= 1 << j
        nb[j] |= 1 << i
    out = []
    for S in range(1 << n):
        seen = todo = S & -S
        while todo:
            b = todo & -todo
            todo -= b
            new = nb[b.bit_length()-1] & S & ~seen
            seen |= new
            todo |= new
        out.append(bool(S) and seen == S)
    return out, nb


def subset_totals(diff):
    return [sum((x for i, x in enumerate(diff) if mask >> i & 1), start=F(0))
            for mask in range(1 << len(diff))]


def graph_tests(n, links, h, w):
    N = (1 << n)-1
    con, nb = connected_masks(n, links)
    if not con[N]:
        return None
    best = [F(0)] + [None]*N
    for S in range(1, N+1):
        # Keep connected pieces containing the least bit, no matter whether
        # the complement is connected. Its entries were tabulated earlier.
        cost = lambda U: abs(w[U])-abs(h[U])
        best[S] = max([cost(S)]*int(con[S])+[
            best[S ^ U]+cost(U) for U in submasks(S) if U & (S & -S) and con[U]])
    gap = best[N]/2
    nbonds = passes = 0
    for X in submasks(N):
        Y = N ^ X
        if X > Y or h[X] or not con[X] or not con[Y]:
            continue
        nbonds += 1
        entries = []
        for S, other, sign in ((X, Y, -1), (Y, X, 1)):
            roots = sum(1 << i for i in range(n) if S >> i & 1 and nb[i] & other)
            for U in submasks(S):
                if con[U] and con[S ^ U] and (S ^ U) & roots:
                    entries.append(sign*h[U])
        passes += min(entries) < 0 < max(entries)
    end = [i for i in range(n) if nb[i].bit_count() == 1]
    is_path = len(end) == 2 and len(links) == n-1
    if is_path:
        order, P, prefix = [], 0, []
        x = end[0]
        for _ in range(n):
            order.append(x)
            P |= 1 << x
            if P != N:
                prefix.append(h[P])
                x = (nb[x] & ~P).bit_length()-1
        exact = min(prefix) < 0 < max(prefix)
        assert bool(passes) == (exact and 0 in prefix)
    else:
        exact = True
    return gap, int(is_path), int(exact), nbonds, passes


def sweep():
    rows = []
    groups = Counter()
    rng = np.random.default_rng(20261228)
    graph_samples = []
    # Labeled undirected graphs. Labels specify energies before enumeration.
    for r in ((3, 7, 8), (4, 13, 11, 12), (2, 3, 4, 5), (2, 13, 12, 5, 14), (1, 3, 5, 7, 9)):
        n = len(r)
        candidates = list(combinations(range(n), 2))
        p, hot, warm = c.shifts(r)
        h, w = subset_totals(hot), subset_totals(warm)
        name = " ".join(map(str, r))
        count = 0
        for mask in range(1 << len(candidates)):
            if mask.bit_count() < n-1:
                continue
            links = tuple(e for j, e in enumerate(candidates) if mask >> j & 1)
            test = graph_tests(n, links, h, w)
            if test is None:
                continue
            gap, path, exact, nb, ok = test
            count += 1
            if n <= 4 or len(links) == n-1 or mask % 17 == 0:
                # Independent partition enumeration by deleting edge sets.
                assert gap == max(x["gap"] for x in c.gap_table(r, links))
                groups["second_partition_check"] += 1
            rows.append(dict(labels=name, graph=mask, edges=len(links), path=path,
                             exact=exact, balanced=nb, passing=ok, limiting_gap=gap))
            groups["balanced"] += int(nb>0)
            groups["unbounded"] += int(ok>0)
            groups["no_cancellation"] += int(not exact)
            # A fixed random rate choice per graph and two separated times.
            coeff = 10.**rng.uniform(-3, 1, len(links))
            pi, h0, w0, L, lam, v = spectral(r, links, coeff)
            t = 10.**rng.uniform(-2, 1)
            R = 10.**rng.uniform(0, 5)
            analytic = float(gap)+(n-1)*np.ptp(h0/pi)/(4*math.e*R)
            def signed(a, s):
                return pi*(v@(np.exp(-lam*s)*(a@v)))
            actual = (np.linalg.norm(signed(w0, t*R), 1)-np.linalg.norm(signed(h0, t), 1))/2
            assert actual <= analytic+2e-10
            # Apparent cancellation at extreme contrasts is not a test for exact equality.
            graph_samples.append(dict(labels=name, graph=mask, t=t, R=R,
                                      conductances=" ".join(str(float(x)) for x in coeff),
                                      gap=actual, upper=analytic, slack=analytic-actual))
        assert count == {3:4, 4:38, 5:728}[n]
    c.dump("graphs", rows)
    c.dump("semigroups", graph_samples)
    return dict(graph_cases=len(rows), **groups, seed=20261228,
                minimum_bound_slack=min(row["slack"] for row in graph_samples))


def main():
    result = dict(exact=c.main(), path=path_dynamics(), samples=sweep(),
                  python=sys.version.split()[0], numpy=np.__version__, scipy=scipy.__version__)
    data = json.dumps(result, indent=2)+"\n"
    (OUT / "checks.json").write_text(data, encoding="utf-8", newline="\n")
    print(data)


if __name__ == "__main__":
    main()
