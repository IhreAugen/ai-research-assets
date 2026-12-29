"""Dimensionless analytic functions and tabular I/O. Natural logarithms."""
from math import atanh, exp, expm1, inf, log, log1p, sqrt
from pathlib import Path
import csv
from scipy.optimize import brentq, minimize_scalar

HERE = Path(__file__).resolve().parent


def table(filename, rows):
    assert rows
    with (HERE/(filename+".csv")).open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        for row in rows:
            assert row.keys() == rows[0].keys()
            w.writerow({k: format(v, ".14g") if isinstance(v, float) else v
                        for k, v in row.items()})


def chi(p):
    return p*(1-p)


def activity(p, r):
    return p+r-2*p*r


def flux_cost(p, r):
    return (p-r)*(log(p/r)+log((1-r)/(1-p)))


def joint(a, u):
    """Contact cost per attempt at fixed activity fraction and variance rate."""
    if a == .5 and u == 0:
        return 0.
    if not (0 < a < 1 and a*(a-.5) < u < .5*a):
        return inf
    z = abs(u)/(sqrt(.25-.5*a+u)*a)
    return 2*a*z*atanh(z) if z < 1 else inf


def compressed(a, past, future):
    """past and future are SIGNED excesses divided by the attempt count."""
    if not (0 < a < 1 and past > -.5*a and future > -.5*a and
            max(a*(a-.5), future) < min(.5*a, -past)):
        raise ValueError("infeasible compressed data for a finite interior model")
    u = max(future, min(-past, max(0., a-.5)))
    return joint(a, u)


def attempt(d):
    """Return (entropy per attempt, a, p, r) at signed excess d or its limit."""
    if not -1/16 < d < .5:
        raise ValueError("signed excess outside the open domain")
    # y = p-1/2 > 0.  |y-d/y| < 1/2 fixes the search interval.
    y_min = abs(sqrt(1+16*d)-1)/4
    y_max = min(.5, (1+sqrt(1+16*d))/4)
    if d == 0:
        return 0., .25, .5+sqrt(1/8), .5+sqrt(1/8)
    opt = minimize_scalar(lambda y: flux_cost(.5+y, .5+y-d/y)/d**2,
                          bounds=(y_min, y_max), method="bounded",
                          options={"xatol": 1e-14, "maxiter": 300})
    assert opt.success
    p = .5+opt.x
    r = p-d/opt.x
    return opt.fun*d*d, activity(p, r), p, r


def bound(R, D):
    """Entropy bound for jump count R and a nonnegative excess D."""
    assert R > 0 and 0 <= D < R/2
    return 4*D*atanh(2*D/R)


def allowance(W, L):
    """Convex perspective inverse. Avoid overflowing e/W for tiny W."""
    assert W >= 0 and L >= 0
    if min(W, L) == 0:
        return 0.
    def residual(t):
        # t=log((W+e)/W).  (W+e)t-e = W(1+(t-1)exp t).
        if t < 1.e-3:
            return W*t*t*(.5+t*(1/3+t*(1/8+t*(1/30+t/144))))-L
        if t < 1:
            return W*(t+(t-1)*expm1(t))-L
        return W+exp(log(W)+t)*(t-1)-L
    upper = max(2., log(L)-log(W)+2.)
    t = brentq(residual, 0., upper, xtol=1.e-25, rtol=2.e-15)
    return W*expm1(t) if t < 700 else exp(log(W)+t)-W
