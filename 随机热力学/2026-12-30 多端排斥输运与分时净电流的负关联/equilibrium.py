"""Construct finite single-density equilibrium witnesses for three windows.

Only the middle variance and jumps, and the three off-diagonals are fixed.
The two unspecified variances are outputs, never fitted as inputs.
"""
from itertools import combinations
from math import ceil, exp, expm1, log, log1p, sqrt
import numpy as np
from scipy.optimize import brentq, linprog
from formulae import table, allowance, chi


def p(t):
    return -expm1(-t)


def phi(t):
    return t/p(t)-1


def inverse(y):
    return brentq(lambda t: phi(t)-y, 1.e-15, 2*(1+y), xtol=1.e-14)


def check(h, R, B, F, W):
    return (0 < h < R/2 and 0 <= B < h and 0 <= F < h and
            W >= 0 and B+F-h < allowance(W, R/2-h))


def equilibrium(h, R, B, F, W, pid):
    assert check(h, R, B, F, W)
    L = R*.5-h
    upper = min(B, F, allowance(W, L))
    if B+F < h:
        m = 0.
    else:
        m = (B+F-h+upper)/2
    s = .5+.5*max(B/h, F/h, (B+F)/(h+m))
    x = np.array([m, B/s-m, F/s-m, h+m-(B+F)/s])
    assert abs(x.sum()-h) < 2.e-14 and x.min() >= 0 and x[-1] > 0
    # Pick a real-weight shared exposure, then move all remaining targets
    # into the interval spanned by two singleton exposures.
    mid = .5*(log1p(m/W)+inverse(L/m)) if m else 0.
    other = inverse((L-m*(phi(mid) if m else 0))/(h-m))
    lo, hi = other*.5, other*1.5
    frac = (phi(hi)-phi(other))/(phi(hi)-phi(lo))
    for power in range(6, 48):
        c = 2.**(-power)
        blocks = []
        for name, value, a, left, right in (("both", m, mid, s, s),
                                             ("past", x[1], other, s, 0.),
                                             ("future", x[2], other, 0., s)):
            if value:
                count = ceil(value/(c*p(a)))
                tau = -log1p(-value/(count*c))
                blocks.append((name, count, left, tau, right))
        rem = L-sum(n*c*(t-p(t)) for _, n, _, t, _ in blocks)
        w = W-sum(n*c*l*exp(-t)*r for _, n, l, t, r in blocks)
        if w < 0 or rem <= 0:
            continue
        n1 = ceil(x[-1]*frac/(c*p(lo)))
        n2 = ceil(x[-1]*(1-frac)/(c*p(hi)))
        total = x[-1]+rem
        avg = total/((n1+n2)*c)
        def second(t):
            return (total/c-n1*t)/n2
        def mismatch(t):
            return c*(n1*p(t)+n2*p(second(t)))-x[-1]
        if not mismatch(0.) < 0 < mismatch(avg):
            continue
        t1 = brentq(mismatch, 0., avg, xtol=1.e-15)
        blocks += [("single_a", n1, 0., t1, 0.), ("single_b", n2, 0., second(t1), 0.)]
        if w:
            n = ceil(w/(.5*c))
            blocks.append(("outer", n, sqrt(w/(n*c)), 0., sqrt(w/(n*c))))
        break
    else:
        raise ValueError("integer refinement failed")
    density = 2*c/(1+sqrt(1-4*c))
    actual = np.zeros(5)
    steps = []
    for name, n, left, tau, right in blocks:
        assert min(left, right, tau) >= 0 and max(left, right) < 1
        val = p(tau)
        actual += n*chi(density)*np.array([val, 2*tau, val*left, val*right,
                                         left*right*(1-val)])
        steps.append(dict(case=pid, kind=name, sites=n, density=density,
                          early=-log1p(-left), middle=tau, late=-log1p(-right)))
    error = np.max(np.abs(actual-[h, R, B, F, W]))
    assert error < 1.e-12
    return dict(case=pid, h=h, R=R, B=B, F=F, W=W, sites=sum(x[1] for x in blocks),
                allowance=allowance(W, L), residual=error), steps


def atom(q):
    m = len(q)
    return np.r_[q, [q[i]*q[j]*np.prod(1-q[i+1:j])
                     for i, j in combinations(range(m), 2)]]


def atoms(cap):
    m = len(cap)
    return np.array([atom(cap*((s >> np.arange(m)) & 1))
                     for s in range(1, 2**m)]).T


def full_cone():
    rng = np.random.default_rng(20261230)
    results = []
    for m in range(2, 9):
        edges = list(combinations(range(m), 2))
        unlimited = atoms(np.ones(m))
        for trial in range(14):
            rho = rng.uniform(.24, .98, m)
            probs = rho*rng.random((m+2, m))
            w = rng.uniform(.02, .2, len(probs))
            C = sum(a*atom(p) for a, p in zip(w, probs))
            capped = atoms(rho)
            weights = []
            for s in range(1, 2**m):
                on = ((s >> np.arange(m)) & 1).astype(bool)
                weights.append(w @ np.prod(np.where(on, probs/rho, 1-probs/rho), axis=1))
            e1 = np.max(np.abs(capped @ weights-C))
            # Independent positive case under uncapped half-variance conditions.
            v = rng.uniform(0., 1., len(edges))*(rng.random(len(edges)) > .35)
            v[0] = .2
            T = np.zeros((m, m))
            for x, (i, j) in zip(v, edges):
                T[i, j] = x
            h = np.maximum(T.sum(axis=1), T.sum(axis=0))
            y = np.r_[h, v]
            pos = linprog(np.ones(unlimited.shape[1]), A_eq=unlimited, b_eq=y)
            assert pos.success
            e2 = np.max(np.abs(unlimited @ pos.x-y))
            y[0] *= .99
            neg = linprog(np.ones(unlimited.shape[1]), A_eq=unlimited, b_eq=y)
            assert neg.status == 2 and max(e1, e2) < 1.e-10
            results.append(dict(m=m, trial=trial, atoms=len(weights), mixture=e1,
                                LP=e2, negative_status=neg.status))
    return results


if __name__ == "__main__":
    W0 = brentq(lambda x: allowance(x, .55)-.28, 1.e-9, 1., xtol=1.e-15)
    cases = [(.45, 2., .35, .38, W0+d) for d in (1.e-5, .0001, .001, .005, .01, .1)]
    cases += [(.45, 2., .05, .3, 0.), (.45, 2., .05, .3, .02),
              (.45, 2., 0., 0., 0.), (.45, 2., .23, .22, .0001)]
    assert not check(.45, 2., .35, .38, W0-1.e-6)
    stats, sites = [], []
    for j, data in enumerate(cases):
        row, steps = equilibrium(*data, j)
        stats.append(row)
        sites.extend(steps)
    table("equilibrium", stats)
    table("sites", sites)
    out = full_cone()
    table("cone", out)
    print("critical W", W0, "worst residual", max(x["residual"] for x in stats))
    print("cone cases", len(out), max(max(x["mixture"], x["LP"]) for x in out))
