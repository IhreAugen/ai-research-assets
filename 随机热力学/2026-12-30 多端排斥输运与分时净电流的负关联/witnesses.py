"""Sharp constructions. All reservoir schedules are deterministic.

Pair every controlled site with its particle--hole complement. Calculations
below are for one of them. Even multiplicities include the reflected partners.
"""
from math import exp, expm1, log, log1p, atanh, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from formulae import (table, chi, joint, compressed, bound, allowance, flux_cost,
                      attempt, activity)


def reset(t):
    return -expm1(-t)


def row_point(q, R, z, n):
    # n sites; q is the sum of the minority probabilities.
    q1 = q+z*R
    assert min(q, q1) > 0 and max(q, q1) < n/2
    t = ((1-z)*log1p(z*R/q)-(1+z)*log1p(-z*R/(n-q)))/(2*z)
    b, b1 = q*(1-q/n), q1*(1-q1/n)
    U = (b1-b)/2
    h = U+b*reset(t)
    return h, U, t


def row_example(R, h, B, F, z, n):
    assert 0 < 2*h < R and B+F < 2*h and abs(z) < 1
    assert F-h < z*R/2 < h-B
    low = max(0., -z*R)+1.e-9*R
    high = n*.24
    q = brentq(lambda x: row_point(x, R, z, n)[0]-h, low, high,
               xtol=1.e-14, rtol=2.e-15)
    h1, u, t = row_point(q, R, z, n)
    b, f = B/(h1-u), F/(h1+u)
    assert min(b, f) >= 0 and max(b, f) < 1
    # Independent integration in minority-density coordinates.
    def rates(x):
        p = 1-x/n
        r = p*(1-z)/(1+z-2*p*z)
        dt = (1-z+2*z*x/n)/(2*z*x*(1-x/n))
        return p, r, dt
    def integrand(x, func):
        p, r, dt = rates(x)
        return n*dt*func(p, r)
    vals = [quad(integrand, q, q+z*R, args=(func,), epsabs=1.e-11,
                 epsrel=3.e-12)[0] for func in (activity, flux_cost)]
    target = 2*R*z*atanh(z)
    err = max(abs(vals[0]-R), abs(vals[1]-target), abs(h-h1),
              abs(B-b*(h1-u)), abs(F-f*(h1+u)))
    assert err < 2.e-8
    return dict(R=R, h=h, B=B, F=F, z=z, sites=n, q=q, duration=t,
                pre=b, post=f, W=(q*(1-q/n))*exp(-t)*b*f, U=u, Sigma=target,
                minimum=bound(R, max(B-h, F-h, 0)), residual=err)


def sharp_rows():
    result = []
    for j in range(1, 10):
        z = .24+.07*2**(1-j)
        n = 2**(j+6)
        for sign in (1, -1):
            B, F = (.04, .62) if sign == 1 else (.62, .04)
            result.append(dict(kind="ordinary", **row_example(2., .38, B, F, z*sign, n)))
    return result


def split_example(j):
    # W=0 for the concatenation; a future-only and a past-only arm.
    # R=2, h=.45, B=.35, F=.38.  Each ordinary one-sided bound vanishes.
    h, B, F, R = .45, .35, .38, 2.
    s = B+F
    n = 2**(j+6)
    z = 2*(s-h)/R+.08*2**(1-j)
    parts = [row_example(R*B/s, h*B/s, B, 0., -z, n),
             row_example(R*F/s, h*F/s, 0., F, z, n)]
    row = dict(step=j, R=R, h=h, B=B, F=F, W=sum(p["W"] for p in parts),
               sites=2*n, z=z, Sigma=sum(p["Sigma"] for p in parts),
               minimum=bound(R, s-h))
    assert row["W"] == 0
    return row, [dict(kind="split", **p) for p in parts]


def joint_example(a, X, Y, u, n):
    # Unit total attempt count. X and Y are signed backward and forward excesses.
    t = 1/n
    p = .5+sqrt(.25-a/2+u)
    target_r = p-u/(p-.5)
    def stats(r):
        p1 = p+reset(t)*(r-p)
        a1 = 2*chi(r)+(p-r)*(1-2*r)*reset(t)/t
        du = n*(r-p)*reset(t)*(1-p1-p)/2
        h = du+chi(p)*reset(t)/t
        R = n*quad(lambda time: activity(p*exp(-time)+r*reset(time), r), 0, t)[0]
        return p1, a1, du, h, R
    r = brentq(lambda r: stats(r)[1]-a, max(0., target_r-.05), min(1., target_r+.05))
    p1, a1, du, h, R = stats(r)
    pre, post = (X+h)/(h-du), (Y+h)/(h+du)
    assert 0 <= pre < 1 and 0 <= post < 1
    val = n*quad(lambda time: flux_cost(p*exp(-time)+r*reset(time), r), 0., t)[0]
    err = max(abs(R-a), abs(pre*(h-du)-h-X), abs(post*(h+du)-h-Y))
    assert err < 1.e-11 and val >= compressed(a, X, Y)-1.e-10
    return dict(sites=n, a=a, X=X, Y=Y, U=du, h=h, pre=pre, post=post,
                p=p, r=r, end=p1, Sigma=val, minimum=compressed(a, X, Y), residual=err)

def example_slow(t):
    """Preserve the ENTIRE 3x3 covariance exactly as the duration increases."""
    ell, count = .002, 4
    f = chi(ell)
    goal = np.array([[.73, -.35, 0.], [-.35, .9, -.38], [0., -.38, .81]])
    C = np.zeros((3, 3))
    cost = 0.
    R = 0.
    y = []
    v = exp(-t)
    for i, j in ((0, 1), (1, 2)):
        g = -goal[i, j]/(count*reset(t))+v*f
        p = (1-sqrt(1-4*g))/2
        y.append(p)
        C[i, i] += count*(f+g-2*v*f)
        C[j, j] += count*(g+f-2*v*g)
        C[i, j] = C[j, i] = -count*reset(t)*(g-v*f)
        for lab, a, b in ((i, ell, p), (j, p, ell)):
            slope = (b-a)/t
            assert min(a, b)+slope > 0 and max(a, b)+slope < 1
            def integrate(fun):
                return count*t*quad(lambda x: fun(x, x+slope), a, b,
                                    epsabs=2.e-18, epsrel=3.e-12)[0]/(b-a)
            cost += integrate(flux_cost)
            if lab == 1:
                R += integrate(activity)
    # One extra equilibrium site at half filling per window.
    add = np.diag(goal-C)
    assert np.min(add) > 0 and np.max(add) < .5
    duration = -np.log1p(-2*add)
    C += np.diag(-.5*np.expm1(-duration))
    R += .5*duration[1]
    err = np.max(abs(C-goal))
    assert err < 1.e-13 and cost >= bound(R, .28)
    return dict(t=t, p1=y[0], p2=y[1], low=ell, R=R, Sigma=cost,
                lower=bound(R, .28), d1=duration[0], d2=duration[1],
                d3=duration[2], residual=err)


def near_zero():
    # Equilibrium sequence with one common density at each value of t.
    # Choose fixed L=1 by varying susceptibility. The outer probes are finite.
    out = []
    for t in np.geomspace(1.5, 250., 83):
        n = 8
        mass = 1./(t-reset(t))
        assert mass/n <= .25
        r = (1-sqrt(1-4*mass/n))/2
        b = reset(t)
        B = F = mass*b*b
        h = mass*b
        W = mass*b*b*exp(-t)
        R = 2*t*mass
        L = R*.5-h
        e = allowance(W, L)
        assert abs(L-1) < 1.e-12 and B+F-h <= e+1.e-12
        out.append(dict(t=t, sites=n, density=r, B=B, F=F, h=h, R=R,
                        W=W, excess=B+F-h, L=L, allowance=e,
                        ratio=(B+F-h)/e))
    return out


def budgets():
    out = []
    for sign, cap in ((1, .4995), (-1, .06249)):
        for d in np.geomspace(2.e-5, cap, 110):
            d *= sign
            value, a, p, r = attempt(d)
            assert abs(value-joint(a, d)) < 1.e-8
            out.append(dict(d=d, G=value, activity=a, p=p, r=r,
                            quadratic_ratio=value/(64*d*d)))
    return out


def screen():
    # Fixed central row with W either exactly known or bounded above.
    out = []
    for W in [0., *np.geomspace(1.e-16, 1., 241)]:
        e = allowance(W, .55)
        d = max(0., .28-e)
        out.append(dict(W=W, allowance=e, D=d, lower=bound(2., d)))
    return out


def main():
    result = sharp_rows()
    splits, both = [], []
    for j in range(1, 10):
        row, groups = split_example(j)
        result.extend(groups)
        splits.append(row)
        for a, x, y, u, eps in ((.30, -.08, .035, .035, .006),
                                 (.30, .027, -.09, -.027, -.006),
                                 (.67, -.21, .13, .17, 0.)):
            both.append(joint_example(a, x, y, u+eps*2**(1-j), 2**(j+6)))
    table("arms", result)
    table("split", splits)
    table("joint", both)
    table("slow", [example_slow(2**k) for k in range(6, 18)])
    table("resolution", near_zero())
    table("attempts", budgets())
    table("threshold", screen())
    print("split final", splits[-1])
    print("max errors", max(r["residual"] for r in result), max(r["residual"] for r in both))


if __name__ == "__main__":
    main()
