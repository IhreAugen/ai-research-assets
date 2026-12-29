"""Finite-size witnesses near the three-window equilibrium boundary."""
from math import ceil, exp, expm1, log, log1p, sqrt
from scipy.optimize import brentq
from formulae import table, allowance

B, F, h, R = .35, .38, .45, 2.
L = R/2-h
d = B+F-h
W0 = brentq(lambda w: (w+d)*log1p(d/w)-d-L, 1.e-8, 1., xtol=1.e-16)
k0 = int(4*(W0+d))+1
c0 = (W0+d)/k0
slope = d/W0-log1p(d/W0)
constant = ((h-B)**2+(h-F)**2)/(2*c0*slope)


def geometry(W, k, n, s, v):
    """k shared sites, n reused sites. s is outer detection, v gap survival."""
    x, y, t = B/s, F/s, W/s**2
    c = (x+y-h+t)/(k+n*v)
    left = (h-y)/((1-v)*n*c)
    right = (h-x)/((1-v)*n*c)
    together = left+right-left*right
    q = (x+y-h-n*c*v*together)/(k*c)
    assert min(q, left, right) > 0 and max(q, left, right) < 1
    cost = -c*(k*log1p(-q)+n*(log1p(-left)+log1p(-right)))
    return cost, c, q, left, right


def diagnostics(k, n, s, v, c, q, left, right):
    """Recompute moments from the segment formula using the hidden gap clock."""
    h1 = c*(k*q+n*(left+right-v*left*right))
    B1 = c*s*(k*q+n*(left+v*right*(1-left)))
    F1 = c*s*(k*q+n*(right+v*left*(1-right)))
    W1 = c*s*s*(k*(1-q)+n*v*(1-left)*(1-right))
    return h1, B1, F1, W1


def near(delta):
    W = W0+delta
    e = min(B, F, allowance(W, L))
    analytic = 2*((B-e)**2+(F-e)**2)/(L-((W+d)*log1p(d/W)-d))
    # A tiny but strictly positive gap survival means a finite hidden exposure.
    v = .05*delta**3
    k, n = k0, max(1, int(.98*constant/delta))
    for trial in range(100):
        if geometry(W, k, n, 1., v)[0] < R/2:
            break
        n = max(n+1, int(1.03*n))
    else:
        raise ArithmeticError("failed to bracket")
    def residual(s):
        return geometry(W, k, n, s, v)[0]-R/2
    s = brentq(residual, .85, 1., xtol=1.e-15)
    cost, c, q, l, r = geometry(W, k, n, s, v)
    assert 0 < c <= .25 and 0 < s < 1 and k+n >= analytic
    h1, b1, f1, w1 = diagnostics(k, n, s, v, c, q, l, r)
    err = max(abs(h1-h), abs(b1-B), abs(f1-F), abs(w1-W), abs(2*cost-R))
    assert err < 1.e-11
    return dict(delta=delta, W=W, shared=k, reused=n, sites=n+k, lower=analytic,
                asymptote=constant/delta, density=(1-sqrt(1-4*c))/2,
                outer=-log1p(-s), middle_shared=-log1p(-q),
                middle_first=-log1p(-l), hidden=-log(v),
                middle_second=-log1p(-r), residual=err)


if __name__ == "__main__":
    rows = [near(s*10.**(-j)) for j in range(2, 10)
            for s in (1., .8, .6, .4, .2)]
    table("capacity", rows)
    print(W0, k0, c0, constant)
    print("at 1e-5", rows[15], "worst", max(r["residual"] for r in rows))
