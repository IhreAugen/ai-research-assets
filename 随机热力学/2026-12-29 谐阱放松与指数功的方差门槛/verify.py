"""Rebuild all numerical tables and self-checks. Run python -B verify.py."""
import csv
from math import sqrt, log, exp
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq

import errors
import exact
import model as md
import series
import steps

SEED = 2901217
A2 = np.array([[2., .65], [.65, .9]])
B2 = np.array([[.28, -.09], [-.09, .7]])


def clean(x):
    if isinstance(x, (np.floating, float)):
        assert not np.isnan(x)
        return format(float(x), ".15g")
    return x


def save(name, rows):
    rows = list(rows)
    with Path(name+".csv").open("w", newline="", encoding="utf8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            assert row.keys() == rows[0].keys()
            writer.writerow({k: clean(v) for k, v in row.items()})
    return len(rows)


def principal():
    a, b = 1., .25
    assert md.index(a, b, 4) == 2 and md.critical_time(a, b) == 4
    assert np.isinf(md.index(1., 2., 5))
    for t in [4.001, 4.01, 4.05, 4.1, 4.2, 4.25, 4.5, 5, 6, 8, 10, 12, 16, 30]:
        pstar = md.index(a, b, t)
        for key, k in [("optimal", md.scalar_protocol(a, b, t, 2)),
                       ("mean", md.scalar_protocol(a, b, t, 0)),
                       ("linear", lambda s: a+(b-a)*s/t),
                       ("max_index", lambda s: (2*pstar-1)/(2*pstar+s))]:
            seg = [(t, k)]
            m, margin, _, _ = md.propagate(a, b, seg)
            cost = md.mean_cost(a, b, seg)
            if key == "mean":
                low_cost = cost
                assert (t <= 4.2) == np.isinf(m)
            if key == "optimal":
                assert abs(exp(m)/sqrt(t/(t-4))-1) < 2e-8
                opt_cost = cost
            if key == "max_index":
                assert opt_cost > low_cost - 1e-10
            assert exp(m) >= sqrt(t/(t-4))*(1-2e-8)
            yield dict(T=t, design=key, initial=k(0), final=k(t), precision=margin,
                       M2=exp(m), excess_mean_work=cost, index_ceiling=pstar)


def curves():
    t = 4.1
    for u in np.linspace(0, t, 165):
        yield dict(t=u, optimal=md.scalar_protocol(1, .25, t, 2)(u),
                   mean=md.scalar_protocol(1, .25, t, 0)(u), linear=1-.75*u/t,
                   fast=3/(4+u))


def crossings():
    def error(t, linear):
        control = (lambda x: 1-.75*x/t) if linear else md.scalar_protocol(1, .25, t, 0)
        return md.propagate(1, .25, [(t, control)])[1]
    return {k: brentq(lambda t: error(t, k == "linear"), 4, 7)
            for k in ["mean", "linear"]}


def anisotropic():
    # Rotate one stiffness while holding the two spectra fixed.
    eig_a = np.diag([.8, 2.4])
    eig_b = np.diag([.23, .9])
    t = 5.6
    for angle in np.linspace(0, 90, 181):
        c, s = np.cos(np.deg2rad(angle)), np.sin(np.deg2rad(angle))
        rot = np.array([[c, -s], [s, c]])
        b = rot @ eig_b @ rot.T
        tc = md.critical_time(eig_a, b)
        m = np.inf if tc >= t else exp(md.optimal(eig_a, b, t).log_moment)
        yield dict(angle=angle, T=t, Tc=tc, M2=m, exponent=md.index(eig_a, b, t))


def matrix_path():
    opt = md.optimal(A2, B2, 7.)
    for t in np.linspace(0, opt.time, 141):
        k = opt.k(t)
        j = opt.h @ md.inv(opt.line(t))
        yield dict(t=t, K11=k[0, 0], K12=k[0, 1], K22=k[1, 1],
                   J11=j[0, 0], J12=j[0, 1], J22=j[1, 1],
                   min_K=md.eigmin(k))


def matrix_tests():
    rng = np.random.default_rng(SEED)
    for i in range(60):
        size = 1 + i % 5

        def rnd():
            r = rng.normal(size=(size, size))
            return r @ r.T/size + (.4+.5*rng.random())*np.eye(size)
        a, b = rnd(), rnd()
        p = [1.1, 1.5, 2., 2.5, 3., 4.][i//10]
        tc = md.critical_time(a, b, p)
        t = max(0, tc) + [0.09, 1., 3.7][i % 3]
        op = md.optimal(a, b, t, p)
        ml, eig, y, cc = md.propagate(a, b, [(t, op.k)], p)
        def norm(x):
            return float(np.linalg.norm(x))
        j = op.h @ md.inv(op.line(t))
        checks = [abs(op.log_moment-ml), norm(y-op.y(t)), norm(b-y+2*j),
                  norm(op.P-(a-2*p*op.h)), norm(op.terminal_precision()-(p*b-(p-1)*y)),
                  abs(cc-(p-1)*md.logdet(op.line(t)))]
        if size == 1:
            checks.append(abs(md.scalar_slope(a.item(), b.item(), t, p)-op.h.item()))
        # Independent path perturbation, both signs. This does not prove optimality.
        f = rnd()
        f /= norm(f)
        eps = 0.015*min(md.eigmin(op.k(u)) for u in np.linspace(0, t, 81))
        def test(sign):
            def control(u):
                return op.k(u)+sign*eps*np.sin(2*np.pi*u/t)*f
            return md.propagate(a, b, [(t, control)], p)[0]-ml
        plus, minus = test(1), test(-1)
        assert eig > 0 and max(checks) < 1e-8
        assert min(plus, minus) > -1e-10
        yield dict(case=i, size=size, p=p, T=t, Tc=tc, commutator=norm(a@b-b@a),
                   logM=ml, min_R=eig, residual=max(checks), log_gap_plus=plus,
                   log_gap_minus=minus)


def direct():
    rng = np.random.default_rng(SEED+1)
    for i in range(48):
        m = 1+i % 3
        eye = np.eye(m)
        def rand(c):
            v = rng.normal(size=(m, m))
            return c*eye+v@v.T*(.19/m)
        a = rand(1)
        b = rand([.15, .9, 1.2, .45][i % 4])
        n = 1+i % 5
        holds = [(rng.uniform(.03, .16), rand(rng.uniform(.68, 1.05))) for _ in range(n)]
        p = [1.3, 1.7, 2., 2.1][(i//4) % 4]
        m0, e0 = md.jump_moment(a, b, holds, 1)
        m1, e1 = md.jump_moment(a, b, holds, p)
        m2, e2, _, _ = md.propagate(a, b, [(t, lambda x, k=k: k) for t, k in holds], p)
        assert abs(m0) < 1e-11 and e0 > 0 and (e1 > 0) == (e2 > 0)
        err = abs(m1-m2) if e1 > 0 else None
        assert err is None or err < 1e-9
        yield dict(case=i, dim=m, p=p, n=n, precision_R=e2, min_I_pS=e1,
                   logM=m1, logM1=m0, abs_difference=err)


def special():
    tau = -2*log(.9)
    assert np.isinf(md.jump_moment(1, .25, [])[0])
    z, e = md.jump_moment(1, 1, [(tau, .25)])
    m, p0, _, _ = md.propagate(1, 1, [(tau, lambda t: .25)])
    assert abs(exp(2*z)-20/11) < 1e-12 and abs(m-z) < 1.e-10
    cases = []
    for decay in [.9, .8, .75, .5]:
        t = -2*log(decay)
        jf, offset = md.jump_moment(1, 1, [(t, .25)])
        sf, x, _ = steps.propagate_holds(1., 1., [(t, .25)])
        assert (decay >= .8) == np.isfinite(jf) == np.isfinite(sf)
        assert x > 0 or decay == .5
        if x > 0:
            assert abs(1/x-md.propagate(1, 1, [(t, lambda u: .25)])[2].item()) < 1e-10
        cases.append(dict(decay=decay, duration=t, min_I_pS=float(offset),
                          moment=exp(jf) if np.isfinite(jf) else None,
                          reason="finite" if np.isfinite(jf) else
                          "conditional pole" if x == 0 else "terminal precision"))
    return dict(prefix_infinite=True, final_M2=exp(m), short_hold=tau, tests=cases)


def discrete():
    for n in list(range(2, 33)) + [48, 64, 96, 128, 192, 256, 384, 512]:
        d = steps.design(1, 2, 2, n)
        t = d.time
        tc, c2, _ = steps.coefficients(1., 2., 2.)
        assert abs(d.x[-1]-2.) < 1e-11
        assert all(d.holds[i][1] > d.holds[i+1][1] for i in range(n-1))
        residual = abs(steps.propagate_holds(1, .25, d.holds)[1]-2)
        assert residual < 1e-10
        eps = 2/n**2
        holds = d.extend(tc+eps)
        m, x, _ = steps.propagate_holds(1, .25, holds)
        assert x > 2 and m > sqrt((tc+eps)/eps)
        err = None
        if n <= 64:
            # Full path integral at positive margin. No inversion at the pole.
            z, margin = md.jump_moment(1, .25, holds)
            err = abs(exp(z)/m-1)
            assert margin > 0 and err < 1e-8
        yield dict(n=n, Tn=t, penalty=t-tc, n2_penalty=(t-tc)*n*n, C2=c2,
                   x_error=residual, window_T=tc+eps, index_margin=x-2,
                   M2=m, M2_by_n=m/n, predicted=2/sqrt(2-c2),
                   continuous_by_n=sqrt((tc+eps)/eps)/n, direct_error=err)


def residue(a, b, time, p, r):
    """Extract the pole coefficient from the kernel of N.

    r is supplied by the exact construction of the test, not inferred from
    a tolerance. Reject a poor numerical separation anyway.
    """
    d, q = 2*p/time, p-1
    eye = np.eye(len(a))
    c = a+d*eye
    u, v = eigh(c)
    sq = (v*np.sqrt(u))@v.T
    g = md.inv(md.inv(a)+eye/d)
    n = sq@(p*b-q*g)@sq
    vals, vec = eigh(md.sym(n))
    assert np.max(abs(vals[:r])) < 1e-10
    assert len(vals) == r or vals[r] > 1.e-4
    w = 2*vals[r:]/(d+np.sqrt(d*d+4*p*vals[r:]))
    z = sq@vec[:, :r]
    speed = z.T@(g+q*time/(2*p*p)*g@g-b)@z
    log_l = md.logdet(c) - r*log(d) - np.log(d+w).sum()
    log_p = md.logdet(c) + np.log(w/(d+w)).sum()+md.logdet(speed)-2*r*log(d)
    return exp(.5*(p*md.logdet(b)-q*md.logdet(a)-log_p)+p*log_l)


def poles():
    for dim, r in [(1, 1), (2, 1), (3, 2), (3, 3), (5, 2)]:
        a = np.diag(np.linspace(1., 2., dim))
        for p in [1.5, 2., 2.5]:
            time = 6*p-8
            # The endpoint pencil has a known null space at rho=p.
            u = np.eye(dim)[:, :dim-r] + .11*np.ones((dim, dim-r))
            b = (p-1)*md.inv(p*md.inv(a)+time/2*np.eye(dim)-.2*u@u.T)
            assert abs(md.index(a, b, time)-p) < 1e-12
            d = residue(a, b, time, p, r)
            if dim == 1:
                assert abs(d-errors.scalar_residue(1., .25, time)[1]) < 1e-12
            critical = md.optimal(a, b, time, p, boundary=True)
            for gap in (1.e-2, 1.e-3, 1.e-4, 1.e-5, 1.e-6, 5.e-7, 2.5e-7):
                op = md.optimal(a, b, time, p-gap)
                opt = exp(op.log_moment)*gap**(r/2)
                m, e, _, _ = md.propagate(a, b, [(time, critical.k)], p-gap)
                fixed = exp(m)*gap**(r/2)
                assert e > 0 and fixed/opt >= 1-1.e-7
                observed = max(abs(opt/d-1), abs(fixed/d-1))
                if gap <= 5.e-7:
                    assert observed < 2.e-5
                yield dict(dim=dim, multiplicity=r, rho=p, T=time, gap=gap,
                           residue=d, scaled_optimal=opt, scaled_fixed=fixed,
                           relative_optimal=opt/d-1, relative_fixed=fixed/d-1,
                           within_2e_5=int(observed < 2.e-5))


def risk():
    for t in [0., .5, 1., 1.5, 2., 2.5, 3., 3.5, 3.9, 4., 4.1, 5., 6., 8., 10.]:
        rho, d = errors.scalar_residue(1., .25, t)
        if t <= 4:
            c, bias, mse = errors.constants(rho, 1, d)
        else:
            c = d/(rho*sqrt(np.pi))
            mse = sqrt(t/(t-4))-1
            bias = mse/2
        yield dict(T=t, rho=rho, residue=d, tail_coefficient_at_max_index=c,
                   power=1-min(2, rho), log_power=-.5 if t < 4 else .5 if t == 4 else 0.,
                   bias_coefficient=bias, mse_coefficient=mse,
                   design="max_index" if t <= 4 else "optimal_M2")


def check_example(data):
    recipe = [(float(t), float(k)) for k, t in exact.RECIPE]
    value, x, _ = steps.propagate_holds(1, .25, recipe)
    mv, ev = md.jump_moment(1, .25, recipe)
    mi, ei, _, _ = md.propagate(1, .25, [(t, lambda s, k=k: k) for t, k in recipe])
    lo, hi = map(float, data["strict_four"]["M2_squared"])
    assert lo < value*value < hi and x > 2 and min(ev, ei) > 0
    assert max(abs(exp(mv)/value-1), abs(exp(mi)/value-1)) < 1.e-8
    return dict(M2=value, x_end=float(x), spectral=exp(mv), conditional=exp(mi))


def run():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    data = exact.run()
    checks = dict(seed=SEED, series=series.expand(), crossings_numerical=crossings(),
                  example=check_example(data), double_quench=special())
    for name, f in [("scalar", principal), ("curves", curves), ("orientation", anisotropic),
                    ("matrix_path", matrix_path), ("matrix_checks", matrix_tests),
                    ("forward", direct), ("window", discrete), ("orders", series.scan),
                    ("poles", poles), ("risk", risk), ("pareto", errors.compare)]:
        rows = list(f())
        count = save(name, rows)
        print(name, count, "rows checked", flush=True)
        if name == "matrix_checks":
            checks["matrix"] = dict(cases=count, max_residual=max(v["residual"] for v in rows),
                                    min_tested_gap=min(min(v["log_gap_plus"], v["log_gap_minus"])
                                                       for v in rows),
                                    noncommuting=sum(x["commutator"] > 1.e-10 for x in rows))
        elif name == "forward":
            good = [v for v in rows if v["abs_difference"] is not None]
            checks["full_jump_law"] = dict(finite=len(good), divergent=count-len(good),
                                           log_M1_max=max(abs(v["logM1"]) for v in rows),
                                           max_difference=max(v["abs_difference"] for v in good))
        elif name == "window":
            checks["last_hold"] = dict(max_direct_error=max(v["direct_error"] or 0 for v in rows),
                                       last_value=rows[-1]["M2_by_n"], predicted=rows[-1]["predicted"])
        elif name == "poles":
            checks["poles"] = dict(cases=count, smallest_gap=2.5e-7,
                                   misses_at_initial_gap_1e_6=[
                                       [v["dim"], v["multiplicity"], v["rho"]]
                                       for v in rows if v["gap"] == 1.e-6 and not v["within_2e_5"]],
                                   max_relative_at_smallest_gap=max(
                max(abs(v["relative_optimal"]), abs(v["relative_fixed"]))
                for v in rows if v["gap"] == 2.5e-7))
        elif name == "pareto":
            checks["pareto"] = dict(max_relative_check=max(v["relative_check"] for v in rows))
    exact.write("checks.json", checks)
    print("All checks passed.")


if __name__ == "__main__":
    run()
