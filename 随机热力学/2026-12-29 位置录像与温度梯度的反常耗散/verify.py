"""One-command reproduction of the tables and checks. Run figure.py afterwards."""
import csv
import json
from pathlib import Path
import numpy as np
from flint import arb, acb, ctx

import algebra
import certify
import poles
import periodic
import simulate
import switchpoint
from blocks import brackets, read_movie, sinusoid
from limits import (clean_to_dense, continuous, cubic_loss, folded, slow, slope,
                    threshold, wrapped_information, BEST_SPACING, BEST_GAIN, CLEAN, DENSE)
from optics import ratio, kernel, observation_cov, shape, cross
from ring import best_limit, gain_limit, prediction, ring


def save(name, rows):
    with Path(name).open("w", encoding="utf8", newline="") as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def compare(records):
    rows = []
    ctx.prec = 192
    for a in np.geomspace(.02, 100., 141):
        exact = certify.evaluate(arb(a))/arb(a)
        assert exact.rel_accuracy_bits() > 96
        f = ratio(a)
        rows.append(dict(a=a, fraction=f, direct=float(exact), discrepancy=abs(f-float(exact))))
    save("crosscheck.csv", rows)
    records["noiseless_max_discrepancy"] = max(x["discrepancy"] for x in rows)
    assert records["noiseless_max_discrepancy"] < 1e-13
    rows = []
    for a, L, kind in [(1, 1, "pair"), (3, 5, "pair"), (1, 10, "right"),
                       (10, 5, "left"), (10, 100, "right"), (.5, .1, "pair"),
                       (.2, 1, "pair"), (2.9, 4.077, "pair"), (6, 1, "left")]:
        r = np.sqrt(L/a)
        value = poles.camera(acb(a), acb(L), kind)
        assert value.imag.contains(0) and value.real.rel_accuracy_bits() > 94
        f = ratio(a, r)
        lo = folded(a, r, 80, 8)
        hi = folded(a, r, 144, 24)
        rows.append(dict(a=a, lam=L, r=r, spectral=f, poles=float(value.real),
                         folded_8=lo, folded_24=hi, closed_gap=abs(f-float(value.real)),
                         folded_gap=abs(f-hi)))
    save("noisy_check.csv", rows)
    records["pole_max_discrepancy"] = max(x["closed_gap"] for x in rows)
    records["folded_max_discrepancy"] = max(x["folded_gap"] for x in rows)
    assert records["pole_max_discrepancy"] < 1e-13
    assert records["folded_max_discrepancy"] < 1e-8

    # Check measurement correlations, a full row of the smoother and sign reversal.
    rows = []
    for a, r in ((.4, 0.), (.6, .2), (2., .7), (3., 1.)):
        j, F = kernel(a, r, 50, 512)
        for x in np.linspace(0, 1, 7):
            K = shape(a, a*x) @ F.T
            obs = observation_cov(a, r, 101)
            rhs = cross(a, a*x, j)
            gap = np.max(np.abs(K-np.linalg.solve(obs, rhs)))
            assert gap < 1e-12
            rows.append(dict(a=a, r=r, phase=x, gap=gap,
                             **{"weight_%+d" % i: K[i+50] for i in range(-4, 5)}))
    save("filter.csv", rows)
    records["filter_max_discrepancy"] = max(x["gap"] for x in rows)
    q = np.array([.96, 1.03, 1.01, 1.07, 1.065, 1.08, 1.15,
                  1.12, 1.19, 1.27, 1.29, 1.23, 1.24])
    scores = [read_movie(v, .08, .032, 1., sinusoid, 6) for v in (q, q[::-1], q-1)]
    assert abs(scores[0]+scores[1])+abs(scores[0]-scores[2]) < 1.e-12
    records["forward_backward_shifted_example"] = scores

    rows = []
    for a, r in [(.5, .25), (1, 0), (1, 1), (3, .25)]:
        f = ratio(a, r)
        for n in [4, 8, 16, 32, 64, 128]:
            lo, hi, raw, alpha = brackets(a, r, n, order=10)
            assert 0 < lo < f < hi < 1
            rows.append(dict(a=a, r=r, gaps=n, lower=lo, fraction=f, upper=hi,
                             raw_projection=raw, endpoint=alpha, width_times_L=n*a*(hi-lo)))
    save("blocks.csv", rows)
    records["max_block_width_times_L"] = max(x["width_times_L"] for x in rows)


def laws(records):
    rows = []
    for k in [0., .001, .01, .05, .1, 1., 10., 100., 1000.]:
        c, direct = clean_to_dense(k), cubic_loss(k)
        assert abs(c-direct) < 2e-11*(1+c)
        assert c > DENSE*k**.75
        for a in [.1, .05, .02, .01, .005]:
            f = ratio(a, np.sqrt(k*a**3))
            rows.append(dict(kappa=k, a=a, observed=(1-f)/a**3, predicted=c,
                             integral=direct, dense=DENSE*k**.75))
    save("crossover.csv", rows)
    assert abs(clean_to_dense(0.)-CLEAN) < 1.e-14
    rows = []
    for L in [.01, .05, .5, 1., 10.]:
        for a in [.2, .1, .05, .03]:
            f = ratio(a, np.sqrt(L/a))
            q = continuous(L)
            rows.append(dict(lam=L, a=a, discrete=f, continuous=q,
                             observed=(f-q)/a**4, predicted=slope(L)/360))
            if a == .03:
                assert abs((f-q)/a**4/(slope(L)/360)-1) < .002
    save("dense_correction.csv", rows)
    rows = []
    for k in [0., .1, 1., 10., 100., 1000.]:
        for a in [10., 30., 100., 1000., 1.e4]:
            val = a*a*ratio(a, np.sqrt(k*a))
            rows.append(dict(kappa=k, a=a, observed=val, predicted=slow(k)))
            if a == 1.e4:
                assert abs(val/slow(k)-1) < 4.e-4
    save("slow.csv", rows)
    records["dense_threshold"] = {str(q): threshold(q) for q in [.01, .1, .5, .9, .99]}
    rows = []
    for s in [.01, .04, .05, .1, .15, .2, .25, .3, .4, .5, .7, 1.]:
        J = wrapped_information(s)
        assert abs(J/wrapped_information(s, 256)-1) < 2e-12
        rows.append(dict(sigma=s, unwrapped=1/s**2, wrapped=J, ratio=J*s*s))
    save("wrapped.csv", rows)
    assert abs(wrapped_information(1.)/(8*np.pi**2*np.exp(-4*np.pi**2))-1) < 1e-13

def design(records):
    # Sample the conditional fraction, regular fixed-precision profiles and weak budgets.
    rows = []
    for a in np.geomspace(.04, 40, 185):
        f = ratio(a)
        rows.append(dict(a=a, clean=f, per_frame=a*f, r01=ratio(a, .1), r1=ratio(a, 1.)))
    save("resolution.csv", rows)
    rows = []
    for L in [1., 3., 4.077430725783842, 5., 10., 100., 1.e4, 1.e6]:
        g = continuous(L)
        for a in np.linspace(.2, 5.2, 151) if L <= 10 else np.sqrt(L)*np.linspace(.05, 2., 151):
            f = ratio(a, np.sqrt(L/a))
            rows.append(dict(lam=L, a=a, b=a/np.sqrt(L), fraction=f, dense=g, gain=f/g))
            assert L*f < 2*BEST_GAIN
    save("budget.csv", rows)
    rows = []
    for q in np.linspace(0., .98, 99):
        a = BEST_SPACING
        alt = a*np.array([1-q, 1+q])
        same = np.array([a, a])
        g1 = periodic.periodic(alt, same)
        g2 = periodic.periodic(same, alt)
        g3 = periodic.periodic(alt, alt)
        for val in (g1, g2, g3):
            assert val <= BEST_GAIN+5e-13
        rows.append(dict(contrast=q, unequal_time=g1, unequal_precision=g2, both=g3))
    save("alternating.csv", rows)
    # Same test with long periodic patterns, including orientations and subdivisions.
    rng = np.random.default_rng(2812221)
    rows = []
    for period in [1, 2, 3, 4, 6, 9]:
        for i in range(24):
            a, p = np.exp(rng.uniform(-1.5, 1.5, (2, period)))
            val = periodic.periodic(a, p)
            other = periodic.periodic(a[::-1], np.roll(p[::-1], 1), pad=96)
            assert abs(val-other) < 2e-11
            assert val <= BEST_GAIN
            rows.append(dict(period=period, i=i, gain=val, reversed=other,
                             gaps=" ".join(map(str, a)), precisions=" ".join(map(str, p))))
    save("patterns.csv", rows)
    records["regular_weak_optimum"] = dict(spacing=BEST_SPACING, gain=BEST_GAIN)
    assert abs(periodic.periodic([BEST_SPACING], [BEST_SPACING])-BEST_GAIN) < 1e-13
    rows = []
    b, g = best_limit()
    assert abs(g-gain_limit(b, 512)) < 2e-14 and 1 < g < BEST_GAIN
    records["ring_weak_candidate"] = dict(spacing=b, gain=g)
    for L in [1, 5, 10, 100, 1000, 10000, 1000000]:
        val = ring(b*np.sqrt(L), L, order=32)
        duplicate = ring(b*np.sqrt(L), L, order=64)
        assert abs(val-duplicate) < 2.e-12
        rows.append(dict(Lambda=L, a=b*np.sqrt(L), dense=ring(0., L), periodic=val,
                         gain=val/ring(0., L), weak_limit=g))
    save("ring_design.csv", rows)


def arrow(records):
    cases = [(0., 0.), (1., 0.), (10., 0.), (0., .5), (0., 10.), (4., 10.)]
    times = [.02, .05, .125, .25, .5, 1., 2.]
    rows = []
    for a, L in cases:
        rate, first, _ = prediction(times, a, L, size=128, quad=96, method="fd")
        _, second, _ = prediction(times, a, L, size=256, quad=96, method="fd")
        _, spec, flat = prediction(times, a, L, size=112, quad=120, method="cos")
        _, spec2, _ = prediction(times, a, L, size=88, quad=96, method="cos")
        assert abs(rate-2*np.pi**2*.2*ring(a, L)) < 1.e-12
        assert np.all((spec < .5) & (spec > flat))
        for row in zip(times, first, second, spec, spec2, flat):
            H, d1, d2, co, co2, naive = row
            rows.append(dict(a=a, Lambda=L, H=H, rate=rate, fd128=d1, fd256=d2,
                             extrapolate=(4*d2-d1)/3, cos112=co, cos88=co2, mean_only=naive))
    save("ring.csv", rows)
    records["cos_vs_richardson"] = max(abs(r["cos112"]-r["extrapolate"]) for r in rows)
    records["cos_vs_cos"] = max(abs(r["cos112"]-r["cos88"]) for r in rows)
    assert records["cos_vs_richardson"] < 1.e-8
    assert records["cos_vs_cos"] < 1.e-8


def run():
    if not __debug__:
        raise RuntimeError("use Python without -O so checks run")
    records = {}
    # switchpoint.run() also regenerates the clean and local certificates.
    for m in [algebra, periodic, switchpoint]:
        print(m.__name__, flush=True)
        result = m.run()
        if m is switchpoint:
            records["switch"] = {k: result[k] for k in ("lambda_star", "a_star", "boxes")}
    for group in [compare, laws, design, arrow]:
        print(group.__name__, flush=True)
        group(records)
    print("finite mass", flush=True)
    trials = simulate.run()
    records["simulation"] = dict(seed=simulate.SEED, paths=sum(v["paths"] for v in trials
            if v["sensor"] == "full"), H=simulate.H, block=simulate.L,
            comparison="forward sign error against the projected limiting statistic")
    assert all(0 < t["error"] < .5 and t["mean"] > 0 for t in trials)
    assert all(trials[i]["error"] < trials[i+1]["error"] < trials[i+2]["error"]
               for i in range(0, len(trials), 3))
    Path("checks.json").write_bytes((json.dumps(records, indent=2, sort_keys=True)+"\n").encode())
    print(json.dumps(records, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
