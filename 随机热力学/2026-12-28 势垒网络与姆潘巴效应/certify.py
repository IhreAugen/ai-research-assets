"""Exact path designs and finite-contrast bounds. Only Python's standard library."""
import csv
import json
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from pathlib import Path

OUT = Path(__file__).resolve().parent
PATHS = ((4, 13, 11, 12), (4, 13, 12, 11))
RATIOS = (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 10000, 1000000)


def law(r, b):
    z = sum(x**b for x in r)
    return tuple(F(x**b, z) for x in r)


def shifts(r):
    pi = law(r, 3)
    h, w = (tuple(p - q for p, q in zip(law(r, b), pi)) for b in (1, 2))
    return pi, h, w


def prefixes(x):
    return [sum(x[:i]) for i in range(1, len(x))]


def tv(x):
    assert sum(x) == 0
    return sum(map(abs, x)) / 2


def dump(name, rows):
    with (OUT / (name + ".csv")).open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def blocks(n, edges):
    unseen = set(range(n))
    while unseen:
        stack = [min(unseen)]
        seen = set()
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            unseen.remove(x)
            for i, j in edges:
                if i == x:
                    stack.append(j)
                if j == x:
                    stack.append(i)
        yield tuple(sorted(seen))


def partitions(n, edges):
    for mask in product((0, 1), repeat=len(edges)):
        active = [e for bit, e in zip(mask, edges) if bit]
        yield tuple(blocks(n, active))


def aggregate(x, partition):
    return [sum(x[i] for i in part) for part in partition]


def gap_table(r, edges):
    _, h, w = shifts(r)
    for parts in sorted(set(partitions(len(r), edges))):
        dh, dw = (tv(aggregate(x, parts)) for x in (h, w))
        yield dict(order=" ".join(map(str, r)),
                   blocks=" / ".join(" ".join(str(r[i]) for i in p) for p in parts),
                   hot=dh, warm=dw, gap=dw-dh)


def inverse_path(r, steps):
    pi, h, w = shifts(r)
    assert len(steps) == len(r)-1 and min(steps) > 0
    v = [0] + [sum(steps[:i]) for i in range(1, len(r))]
    m = sum(p*x for p, x in zip(pi, v))
    v = [F(x-m) for x in v]
    x = [p*u for p, u in zip(pi, v)]
    c = [-s/d for s, d in zip(prefixes(x), steps)]
    assert min(c) > 0 and sum(x) == 0
    check = [F(0)]*len(r)
    for i, a in enumerate(c):
        check[i] -= a*steps[i]
        check[i+1] += a*steps[i]
    assert check == x
    hot, warm = (sum(a*b for a, b in zip(q, v)) for q in (h, w))
    assert hot == 0 and warm != 0
    # A separate rational lower bound on lambda_3 by deleting the middle link.
    assert len(r) == 4
    floor = min(c[j]*(1/pi[j]+1/pi[j+1]) for j in (0, 2))
    return dict(order=" ".join(map(str, r)), d1=steps[0], d2=steps[1], d3=steps[2],
                c1=c[0], c2=c[1], c3=c[2], hot=hot, warm=warm,
                norm_squared=sum(a*b for a, b in zip(v, x)), lambda2=1, lower3=floor)


def classify_paths():
    rows = []
    for r in sorted(permutations(PATHS[0])):
        _, h, w = shifts(r)
        H = prefixes(h)
        assert all(sum(x) == 0 for x in (h, w))
        exact = min(H) < 0 < max(H)
        gaps = list(gap_table(r, ((0, 1), (1, 2), (2, 3))))
        optimum = max(a["gap"] for a in gaps)
        row = dict(order=" ".join(map(str, r)), H1=H[0], H2=H[1], H3=H[2],
                   cancellation=int(exact), limiting_gap=optimum,
                   maximizing_partition=next(a["blocks"] for a in gaps if a["gap"] == optimum))
        if exact:
            i = H.index(min(H))
            j = H.index(max(H))
            for z in (1, 2, 3):
                d = [F(1)]*3
                d[3-i-j] = F(z)
                q = sum(a*b for a, b in zip(H, d))
                if q > 0:
                    d[i] -= q/H[i]
                else:
                    d[j] -= q/H[j]
                if sum(a*b for a, b in zip(prefixes(w), d)):
                    cert = inverse_path(r, d)
                    break
            else:
                raise AssertionError(r)
            row.update({k: cert[k] for k in ("c1", "c2", "c3", "warm")})
        else:
            row.update({k: "" for k in ("c1", "c2", "c3", "warm")})
        rows.append(row)
    dump("orders", rows)
    return rows


def exponential_upper(x, n=32):
    """1 / Taylor partial sum is a rational upper bound for exp(-x)."""
    assert x >= 0
    return 1 / sum(x**j / factorial(j) for j in range(n+1))


def ceil_to(x, places):
    return F(-((-x.numerator * 10**places) // x.denominator), 10**places)


def interval_design(r, R):
    pi, h, w = shifts(r)
    # Unit observation time. Rates are specified as conductances, not jump rates.
    # All three intervals are independent and closed.
    c_lo, c_hi = F(1), F(2)
    cut_lo, cut_hi = F(1, 2000*R), F(1, 1000*R)
    # Duhamel in total variation. The range of initial density ratios
    # bounds the contrast everywhere across the one removed link.
    oscillation = lambda x: max(a/p for a, p in zip(x, pi)) - min(a/p for a, p in zip(x, pi))
    hot_floor = [c_lo*(1/pi[i]+1/pi[i+1]) for i in (0, 2)]
    hot_local = sum(abs(h[i])*exponential_upper(y) for i, y in zip((0, 2), hot_floor))
    # Both isolated pairs have zero hot imbalance. On their two inner
    # boundary sites the hot density deviations decay at the pair rates.
    impulse = abs(h[1]) / pi[1] / hot_floor[0] + abs(h[2]) / pi[2] / hot_floor[1]
    upper_h = ceil_to(hot_local+cut_hi*impulse, 12)
    lower_w = abs(w[0]+w[1])-cut_hi*R*oscillation(w)
    assert upper_h < F(1, 200) < lower_w
    return dict(order=" ".join(map(str, r)), R=R, t=1, inner_min=c_lo, inner_max=c_hi,
                bridge_min=cut_lo, bridge_max=cut_hi, hot_impulse=impulse,
                range_w=oscillation(w), local_upper_h=ceil_to(hot_local, 12),
                upper_h=upper_h, lower_w=lower_w, gap_at_least=lower_w-upper_h,
                upper_h_decimal=f"{float(upper_h):.12f}", lower_w_decimal=f"{float(lower_w):.12f}")


def detune():
    rows = []
    for k in range(1, 12):
        err = F(1, 10**k)
        for e in (-err, err):
            r = (4, 13+e, 11, 12)
            pi, h, w = shifts(r)
            H = prefixes(h)
            midpoint = H[1]
            X, Y = sum(pi[:2]), sum(pi[2:])
            W = w[0]+w[1]
            assert H[0] > 0 and H[2] > 0
            assert abs(midpoint) < F(1, 200) < -W
            row = dict(error=e, H2=midpoint, W2=W, block_gap=abs(W)-abs(midpoint),
                       cancels=int(e>0), c1="", c2="", c3="", scaled_lower="",
                       scaled_upper="", lower="", upper="")
            if e < 0:
                assert midpoint > 0
                rows.append(row)
                continue
            assert midpoint < 0
            # A fixed generator in which the hot displacement is a pure fast mode.
            z = [x/y for x, y in zip(h, pi)]
            c = [H[i]/(z[i]-z[i+1]) for i in range(3)]
            assert min(c) > 0
            flux = [c[i]*(z[i]-z[i+1]) for i in range(3)]
            assert tuple([flux[0], flux[1]-flux[0], flux[2]-flux[1], -flux[2]]) == h
            M = -midpoint
            a1 = X*Y/pi[1]
            a3 = X*Y/pi[2]
            s1 = M/H[0]
            s3 = M/H[2]
            # Center v=(0,d1,d1+1,d1+1+d3). The interior pair rates
            # satisfy l_i <= (a_i + b_i*s1 + f_i*s3)/d_i. Coupling
            # through edge 2 adds at most C to lambda_3.
            n1 = (pi[0]+pi[1])/pi[1]
            n3 = (pi[2]+pi[3])/pi[2]
            top1 = a1+n1*((1-pi[0])*s1+pi[3]*s3)
            top3 = a3+n3*(pi[0]*s1+(1-pi[3])*s3)
            cross = (X*Y+pi[0]*Y*s1+pi[3]*X*s3)*(1/pi[1]+1/pi[2])
            upper = max((H[0]*top1+H[2]*top3)/M+cross,
                        X*Y/c[1]*(1+c[1]*((pi[0]/X)**2/c[0]+(pi[3]/Y)**2/c[2]))
                        + max(pi[0]*pi[1]/X/c[0], pi[2]*pi[3]/Y/c[2]), F(1))
            lower = X*Y/c[1]
            # Separation and the warm projection for the pure-hot-mode design.
            assert lower > 1 and min(c[i]*(1/pi[i]+1/pi[i+1]) for i in (0, 2)) > 1/lower
            assert prefixes(w)[0] > 0 and prefixes(w)[2] > 0
            assert prefixes(w)[0]*s1+prefixes(w)[2]*s3 < -W
            row.update(c1=c[0], c2=c[1], c3=c[2], scaled_lower=float(e*lower),
                       scaled_upper=float(e*upper), lower=lower, upper=upper)
            rows.append(row)
    dump("detuning", rows)
    return len(rows)


def invisible():
    """Both preparations have the right mass on each side of one bond."""
    r = (1, 6, 7, 3, 4)
    pi, h, w = shifts(r)
    assert prefixes(h)[1] == prefixes(w)[1] == 0
    tab = list(gap_table(r, ((0, 1), (1, 2), (2, 3), (3, 4))))
    assert all(x["gap"] < 0 or x["hot"] == x["warm"] == 0 for x in tab)
    dump("double_balance_partitions", tab)
    rows = []
    for j in range(1, 10):
        eps = F(1, 10**j)
        steps = [31*eps, F(1), 5*eps, 5*eps]
        v0 = [sum(steps[:i]) for i in range(5)]
        avg = sum(a*b for a, b in zip(pi, v0))
        v = [a-avg for a in v0]
        pv = [a*b for a, b in zip(pi, v)]
        c = [-a/b for a, b in zip(prefixes(pv), steps)]
        residual = [F(0)]*5
        for i in range(4):
            residual[i] -= c[i]*steps[i]
            residual[i+1] += c[i]*steps[i]
        assert min(c) > 0 and residual == pv
        hot, warm = (sum(a*b for a, b in zip(x, v)) for x in (h, w))
        assert hot == 0 and warm == F(110, 259)*eps
        # Variance <= block mass times squared oscillation, then Cauchy.
        slow = min(c[0]/sum(pi[:2]), 1/((1/c[2]+1/c[3])*sum(pi[2:])))
        rows.append(dict(epsilon=eps, c1=c[0], c2=c[1], c3=c[2], c4=c[3],
                         hot=hot, warm=warm, lower3=slow))
    dump("double_balance", rows)
    return len(rows)


def main():
    rows = classify_paths()
    gaps = []
    designs = []
    for r in PATHS:
        table = list(gap_table(r, ((0, 1), (1, 2), (2, 3))))
        best = max(a["gap"] for a in table)
        assert best == F(1, 72) and sum(a["gap"] == best for a in table) == 1
        gaps += table
        designs += [interval_design(r, R) for R in RATIOS]
    dump("partitions", gaps)
    five = list(gap_table((2, 13, 12, 5, 14), tuple((i, i+1) for i in range(4))))
    assert len(five) == 16
    assert max(x["gap"] for x in five if x["blocks"].count("/") == 1) == F(14, 6187)
    assert max(x["gap"] for x in five) == F(102492, 21041987)
    dump("five", five)
    dump("rate_boxes", designs)
    exact = [dict(delta=F(1, k), **inverse_path(PATHS[1], (F(11, k), F(1), F(39, k))))
             for k in (10, 50, 100, 500, 1000, 5000, 10000, 100000, 1000000)]
    dump("prescriptions", exact)
    pi, h, w = shifts((3, 7, 8))
    assert h[1] == 0 and w[1] == F(7, 549)
    triangle = []
    for k in [1, 2, 5, 10, 50, 100, 500, 1000]:
        # Conductances are pi_i*pi_j with the 3--8 link enhanced by k+1.
        c = [pi[0]*pi[1], pi[1]*pi[2], (1+k)*pi[0]*pi[2]]
        v = [-pi[1], 1-pi[1], -pi[1]]
        u = [pi[2], 0, -pi[0]]
        for y, lam in ((v, 1), (u, 1+k*(pi[0]+pi[2]))):
            assert all((c[i]*(y[i]-y[(i+1)%3])+c[i-1]*(y[i]-y[i-1])) == lam*pi[i]*y[i]
                       for i in range(3))
        triangle.append(dict(k=k, c37=c[0], c78=c[1], c83=c[2], lambda2=1,
                             lambda3=1+k*(pi[0]+pi[2]), hot=h[1], warm=w[1]))
    dump("triangle", triangle)
    counts = {f"cancel={a},gap_positive={b}":
              sum(x["cancellation"] == a and (x["limiting_gap"] > 0) == b for x in rows)
              for a, b in product((0, 1), repeat=2)}
    result = dict(paths=len(rows), path_groups=counts, detuned=detune(), doubly_balanced=invisible(),
                  arithmetic="rational except display decimals",
                  rate_boxes=len(designs), tolerance="1/200", limit="1/72",
                  lowest_warm_bound=str(min(x["lower_w"] for x in designs)),
                  highest_hot_bound=str(max(x["upper_h"] for x in designs)),
                  prescriptions=len(exact), last_spectral_bound=str(exact[-1]["lower3"]))
    (OUT / "rational.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    return result


if __name__ == "__main__":
    print(main())
