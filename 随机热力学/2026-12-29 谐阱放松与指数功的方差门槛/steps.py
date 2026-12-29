"""Scalar sample-and-hold design and the moment boundary, in double precision.

A design with total time T_n is a boundary schedule. Its p-th moment is
infinite! Extend the last hold strictly or redesign for a larger target x.
"""
from dataclasses import dataclass
from math import atanh, exp, fsum, log, log1p, sqrt

import numpy as np
from scipy.optimize import brentq


def balance(s, a, sign):
    """a=2p-1. F_+ or F_- from the stationarity equation."""
    u = 1 - s*s
    odd = s/u - atanh(s)
    return a*s*s/u + sign*odd


def advance(s, a):
    if s == 0:
        return 0.
    tgt = balance(s, a, -1)
    return brentq(lambda r: balance(r, a, 1) - tgt, 0., s, xtol=1.e-20, rtol=2.e-15)


def shoot(first, a, count):
    r = [first]
    lr = []
    for _ in range(count):
        left = r[-1]
        right = advance(left, a)
        lr.append(log1p((left + right)/(a - left)))
        r.append(right)
    return r, fsum(lr)


@dataclass
class Boundary:
    start: float
    target: float
    order: float
    radii: list
    x: list
    holds: list

    @property
    def time(self):
        return fsum(tau for tau, k in self.holds)

    def extend(self, duration):
        if self.time >= duration:
            raise ValueError("a strict extension is required")
        tau, k = self.holds[-1]
        return self.holds[:-1] + [(tau + (duration - self.time), k)]


def design(start, target, order, count):
    """Globally shortest c=constant holds from x=start to x=target."""
    if order <= 1 or count < 1 or int(count) != count or target <= start or start <= 0:
        raise ValueError("requires p>1, n>=1 and target>start>0")
    p, q = order, order - 1
    if (target/start >= (p/q)**count if count*log(p/q) < 700
            else log(target/start) >= count*log(p/q)):
        raise ValueError("inaccessible target")
    a = 2*p - 1
    delta = log(target/start)
    # Bracket away from s=1. A point that rounds to one is out of range.
    hi = 0.5
    while shoot(hi, a, count)[1] < delta:
        hi = (1 + hi)/2
        if hi == 1:
            raise ArithmeticError("insufficient floating-point resolution")
    first = brentq(lambda s: shoot(s, a, count)[1] - delta, 0., hi, xtol=1.e-19)
    r, _ = shoot(first, a, count)
    x, holds = [start], []
    for s, t in zip(r, r[1:]):
        k = (a-s)/(2*p*x[-1])
        tau = (atanh(s) + atanh(t))/k
        holds.append((tau, k))
        x.append((a + t)/(2*p*k))
    return Boundary(start, target, order, r, x, holds)


def coefficients(start, target, order):
    """T_n = T_infinity + C_2/n^2 + C_4/n^4 + O(n^-6)."""
    a = 2*order - 1
    z, w = start**(1/3), target**(1/3)
    c2 = 2*order * (9/4)*a*a * (w-z)**3
    c4 = 2*order * (243/80*a**4 - 9/2*a**2) * (w-z)**5/(z*w)
    return 2*order*(target-start), c2, c4


def propagate_holds(a, b, holds, order=2.):
    """Exact scalar flow per dwell. Stable near the positive critical target.

    x=1/Y. The logarithmic amplitude comes from the exact conditional
    Gaussian integral and is accumulated before the final equilibrium draw.
    """
    p, q = order, order - 1
    x = 1/a
    cs = []
    for tau, k in holds:
        e = exp(-2*k*tau)
        # For conditional exponent q*(Y-k) the Gaussian denominator is
        # D=1-q*(1/(k*x)-1)*(1-e). On a hold D cannot cross zero twice.
        v = q*(1/(k*x)-1)*(-np.expm1(-2*k*tau))
        if v >= 1:
            return np.inf, 0., np.inf
        cs.append(-0.5*log1p(-v))
        x = 1/(k + (1/x-k)*e/(1-v))
    c = fsum(cs)
    margin = p*b - q/x
    m = exp(c + (p*log(b/a) + log(a/margin))/2) if margin > 0 else np.inf
    return m, x, c


def window_scale(a, b, p):
    q = p-1
    xf = q/(p*b)
    return (b/a)**(p/2)*(a*xf)**q*sqrt(2*p*a*xf*xf/q)
