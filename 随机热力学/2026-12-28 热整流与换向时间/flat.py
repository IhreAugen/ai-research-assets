"""An exact constant-drift construction, with finite-state and jump-trace checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import certify
from math import log
import numpy as np
from scipy.sparse.linalg import expm_multiply


def design(parents, a, b):
    """Index 0 = A. The root is included in parents. The last state is B."""
    n = len(parents)
    one = a/a
    w, z, depth = [one], [one], [0]
    for parent in parents[1:]:
        depth.append(depth[parent]+1)
        odd = depth[-1] % 2
        w.append(w[parent]*(b if odd else 1/a))
        z.append(z[parent]*(a if odd else 1/b))
    W = w.copy()
    for i in range(n-1, 0, -1):
        W[parents[i]] += W[i]
    u = (a-b)/(2*W[0]+a+b)
    l, r = (1-u)/2, (1+u)/2
    rate = [one]+[u*W[i]/(w[i]*(one if depth[i] % 2 else a)) for i in range(1, n)]
    pp, pm = w+[l*a+r*b], z+[l*b+r*a]
    pp, pm = [x/sum(pp) for x in pp], [x/sum(pm) for x in pm]

    def make(hot, cold):
        jj = [(0, n, l*hot, 1), (n, 0, l, -1), (0, n, r*cold, -1), (n, 0, r, 1)]
        for i in range(1, n):
            parent, g = parents[i], rate[i]
            inward = one if depth[i] % 2 else hot
            outward = cold if depth[i] % 2 else one
            jj.extend([(i, parent, g*inward, 1), (parent, i, g*outward, -1)])
        return jj
    return dict(w=w, z=z, S=W[0], d=depth, u=u, l=l, r=r, rates=rate[1:], pp=pp, pm=pm,
                on=make(a, b), off=make(b, a))


def check_one(tree, a, b):
    p = design(tree, a, b)
    u, d = p["u"], p["d"]
    j = []
    for key, side in (("pp", "on"), ("pm", "off")):
        pi = p[key]
        flux = [F(0)]*len(pi)
        drift = flux.copy()
        for i, k, rate, sign in p[side]:
            mass = rate*pi[i]
            flux[k] += mass
            flux[i] -= mass
            drift[i] += sign*rate
        assert set(flux) == {0}
        if key == "pp":
            assert set(drift) == {u}
        j.append(sum(x*y for x, y in zip(pi, drift))/2)
    assert j[0] == u/2 and j[0]/(-j[1]) == p["pp"][0]/p["pm"][0]
    activity = sum(p["pp"][i]*rate for i, _, rate, _ in p["on"])
    early = sum(p["pm"][i]*rate for i, _, rate, _ in p["on"])
    depth = sum(x*y for x, y in zip(d, p["pp"]))
    assert activity == 2*(p["pp"][-1]+u*depth)
    P, M = sum(p["w"]), sum(p["z"])
    Zp, Zm = 1/p["pp"][0], 1/p["pm"][0]
    c, delta = (a+b)/2, a-b
    assert early*Zm == 2*c+u*2*c*(M-P)/delta
    coeff = (a*(1-u)**2+b*(1+u)**2)/2
    rhs = coeff*(M-P-delta)+delta*b*(1+u)**2+2*u*depth*Zp*Zm
    assert (activity-early)*Zp*Zm == rhs > 0
    travel = [F(0)]*len(d)
    for i, k, rate, sign in p["on"][4:]:
        travel[i] += (d[k]-d[i])*rate/u
    assert set(travel[1:]) == {-1}
    return dict(states=len(tree)+1, left=p["l"], right=p["r"], current=j[0], reverse=-j[1],
                max_side=max(p["rates"]), min_side=min(p["rates"]), ratio=-j[0]/j[1],
                variance=activity/4, initial_variance=early/4, mean_tip=max(d)/u,
                mean_swap=sum(x*y for x, y in zip(d, p["pm"]))/u+p["pm"][-1])


def wrong_edges():
    """Given the tree and all bath choices, solve the constant-drift cut equations."""
    examples = bad = good = 0
    a, b = F(3, 5), F(3, 20)
    for n in range(1, 6):
        for parent in product(*(range(k) for k in range(1, n+1))):
            for label in product((-1, 1), repeat=n):
                depth, w = [0], [F(1)]
                for pa, col in zip(parent, label):
                    d = depth[pa]+1
                    depth.append(d)
                    x = a if col > 0 else b
                    w.append(w[pa]*(x if d % 2 else 1/x))
                W = w.copy()
                for i in range(n, 0, -1):
                    W[parent[i-1]] += W[i]
                u = (a-b)/(2*W[0]+a+b)
                inward = [u*W[i]*label[i-1]*(-1)**depth[i]/w[i] for i in range(1, n+1)]
                if min(inward) > 0:
                    good += 1
                    assert all(s == (-1)**d for d, s in zip(depth[1:], label))
                    check_one([0]+list(parent), a, b)
                else:
                    bad += 1
                examples += 1
    return dict(increasing_tree_labelings=examples, positive=good, nonpositive=bad)


def limits(a, b):
    q = b/a
    u = (a-b)/(2*(1+b)/(1-q)+a+b)
    L = u*(a+b+2*a*b)/(a-b)
    H = u*(2+a+b)/(a-b)
    V0 = L*H/(2*(L+H))
    V1 = (a-b)*(4*a*b+a+3*b)/(4*(1+a)*(2*a*b+a-b*b))
    diff = (b*(a-b)*(a*a+6*a*b*b+8*a*b+4*a-2*b**3-b*b)
            /(4*(1+b)*(2*a*b+a-b*b)*(a*a+2*a*b+2*a-b*b)))
    assert diff > 0 and abs(V1-V0-diff) < 1e-13
    return dict(u=u, J=u/2, rate_low=L, rate_high=H, V0=V0, V1=V1, change=V1/V0-1)


def single_swap():
    """Cubic root isolation and exact polynomial identities after clearing denominators."""
    def poly(r):
        return 797*r**3-1491*r**2+1043*r-245
    assert (-2*1491)**2-4*3*797*1043 < 0
    lo, hi = F(47, 100), F(48, 100)
    assert poly(lo) < 0 < poly(hi)
    for _ in range(50):
        mid = (lo+hi)/2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    a, b = F(3, 5), F(3, 20)
    # Polynomial identities of degree at most four tested at five points.
    for r in map(F, range(5)):
        c = a*(1-r)+b*r
        v = [-2*r, (a+b+2)*r-a-b-1, 1+(a+b)*(1-r)]
        den = 9*r-35
        g = (7*r-5)*(20*r-7)/den
        drift = [(1-r)*a-r*b-g*b, 2*r-1, g]
        w1, w2 = c*v[0]-v[1], g*(b*v[0]-v[2])
        assert sum(x*y for x, y in zip(v, drift)) == 0
        assert den*(v[1]*w2-v[2]*w1) == den*poly(r)/40
    return dict(right_interval=[str(lo), str(hi)], right_estimate=float(hi), polynomial=[797, -1491, 1043, -245])


def main(ops, write, trials):
    a, b = F(3, 5), F(3, 20)
    stats = wrong_edges()
    stats["one_swap"] = single_swap()
    raw = []
    for m in (1, 2, 4, 8, 16, 32, 64, 96):
        tree = [0]+list(range(2*m))
        row = check_one(tree, a, b)
        assert 0 < row["min_side"] < row["max_side"] <= 1
        raw.append(dict(m=m, a=a, b=b, **row))
    certify.writer("flat_rational", raw)
    for j in range(2, 35):
        for k in range(1, j):
            limits(F(j, 36), F(k, 36))
    m, a, b = 96, float(a), float(b)
    x = design([0]+list(range(2*m)), a, b)
    p = limits(a, b)
    n = 2*m+2
    jump = [(i, k, r, s*.5) for i, k, r, s in x["on"]]
    pi = np.array(x["pm"])
    Q, D, D2 = ops(n, jump)
    stationary = np.array(x["pp"])
    one = np.ones(n)
    assert max(abs(D.T@one-x["u"]/2)) < 2e-15
    assert max(abs(Q@stationary)) < 2e-15
    assert abs(one@D2@stationary-p["V1"]) < 2e-14
    times = np.linspace(0., 3900., 1301)
    law = expm_multiply(Q, pi, start=0, stop=times[-1], num=len(times))
    core = (D[[-1], :]@law.T).ravel()+(x["r"]-x["l"])*law[:, -1]/2
    heat = D.T@one
    current = law@heat
    noise = law@(D2.T@one)
    hit = 1-expm_multiply(Q[1:, 1:], pi[1:], start=0, stop=times[-1], num=len(times)).sum(axis=1)
    assert max(abs(current-p["J"])) < 1e-11
    write("flat_switch", [dict(t=t, total=current[i], core=core[i], travel=current[i]-core[i],
                               activity_variance=noise[i], hit=hit[i]) for i, t in enumerate(times)])
    stats.update(p)
    stats.update(dict(m=m, seed=184312, runs=12000, max_error=max(abs(current-p["J"])),
                      mean_tip=2*m/x["u"], logR=log(stationary[0]/pi[0]), exact_noise_grid=561))
    data = trials(m, a, b, 0., [(330., 630.), (2600., 2900.)], 12000, np.random.default_rng(184312),
                  configuration=(jump, pi, 184312))
    for row in data:
        del row["h"]
        assert abs(row["exact_mean"]-p["J"]) < 2e-10
    write("flat_trials", data)
    print("flat audit", stats, data, flush=True)
    Path(__file__).with_name("flat_checks.json").write_text(
        json.dumps(stats, indent=2)+"\n", encoding="utf-8", newline="\n")
