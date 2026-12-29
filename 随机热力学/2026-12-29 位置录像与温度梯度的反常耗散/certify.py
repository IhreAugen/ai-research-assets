"""Noiseless OU bridge formula and an interval proof of the best regular period.

Requires python-flint (Arb). All leaf endpoints in the global search are
dyadic rationals. Neither a numerical minimizer nor a quadrature is used.
"""
from fractions import Fraction as Q
import csv
import json
from pathlib import Path
from flint import arb, arb_series, ctx


def evaluate(a):
    """Mean over a cell times the sum of mean cubes of regression kernels.

    The return value is a * F(a,0). Series input gives derivatives as well.
    """
    z = (-a).exp()
    s = (1-z)/(1+z)
    V = 2*(a-2*s)
    diagonal = (1+z*z)/(1-z*z)+2*s*s/V
    offdiag = s*s/V-z/(1-z*z)
    root = ((diagonal-2*offdiag)*(diagonal+2*offdiag)).sqrt()
    D = 1/root
    lam = -2*offdiag/(diagonal+root)
    # u=(exp(-t)+exp(t-a))/(1+z), v=(exp(t-a)-exp(-t))/(1-z)
    # w=u-<u>. E[.] below is a normalized time integral.
    u1 = 2*s/a
    u2 = (1-z*z+2*z*a)/(a*(1+z)**2)
    u3 = (2*(1-z**3)/3+6*z*(1-z))/(a*(1+z)**3)
    w2, w3 = u2-u1**2, u3-3*u1*u2+2*u1**3
    v2 = (1-z*z-2*z*a)/(a*(1-z)**2)
    wv2 = (2*(1-z**3)/3-2*z*(1-z))/(a*(1+z)*(1-z)**2)-u1*v2
    m = 2*(a-1+z)/a**2
    l = -(1+z)/a
    b = (1+z)/2+4/V-D*(1+lam)*(2*a/V)**2/2
    c = (1-z-D*(1-lam))/2
    # C0(t,u) = m+l*(w(t)+w(u))+b*w(t)*w(u)+c*v(t)*v(u)
    same = (m**3+3*m*l*l*w2+l**3*w3
            + 3*w2*(m*l*l+(m*b*b+2*l*l*b)*w2+l*b*b*w3)
            + w3*(l**3+3*l*b*b*w2+b**3*w3)
            + 3*c*c*(v2*v2*m+2*wv2*v2*l+wv2*wv2*b))
    # Right exponential r=p+q*w+h*v and node loading f=y*w+k*v.
    p, q, h = (1-z)/a, (1+z)/2, (1-z)/2
    y, k = (1+lam)*a/V, (1-lam)/2
    r3 = (1-z**3)/(3*a)
    r2f = y*(2*p*q*w2+q*q*w3+h*h*wv2)+2*h*k*(p*v2+q*wv2)
    rf2 = y*y*(p*w2+q*w3)+k*k*(p*v2+q*wv2)+2*y*h*k*wv2
    f3 = y**3*w3 + 3*y*k*k*wv2
    off = (r3*r3/(1-z**3) - 3*D*r2f**2/(1-z*z*lam)
           + 3*D*D*rf2**2/(1-z*lam**2) - D**3*f3**2/(1-lam**3))
    return 3*a*a*(same+2*off)/2


def rational(x):
    return arb(x.numerator)/x.denominator


def jet(left, right, degree=3):
    """Arb series of f(a+X) with a in the interval [left,right]."""
    a = arb(rational((left+right)/2), rational((right-left)/2))
    return evaluate(arb_series([a, 1], prec=degree+1))


def signs(left, right):
    """Enclose f' and f'' by Taylor bounds from the midpoint."""
    center = (left+right)/2
    h = arb(0, rational((right-left)/2))
    f0 = jet(center, center, 3)
    wide = jet(left, right, 4)
    if not wide[4].is_finite():
        return None
    # Lagrange remainder. h^2 and h^3 may be overestimates.
    d2 = 2*f0[2]+h*(6*f0[3]+h*(12*wide[4]))
    d1 = f0[1]+h*(2*f0[2]+h*(3*f0[3]+h*4*wide[4]))
    if d1 > 0:
        return "up"
    if d1 < 0:
        return "down"
    if d2 < 0:
        return "concave"
    return None


def bisect_cover(left, right, depth=0):
    try:
        kind = signs(left, right)
    except (ZeroDivisionError, ValueError):
        kind = None
    if kind:
        yield dict(left=str(left), right=str(right), conclusion=kind, depth=depth)
        return
    if depth >= 18:
        raise ArithmeticError("unresolved interval")
    mid = (left+right)/2
    yield from bisect_cover(left, mid, depth+1)
    yield from bisect_cover(mid, right, depth+1)


def run():
    ctx.prec, ctx.cap = 148, 7
    L, U = Q(3, 2), Q(12)
    leaves = list(bisect_cover(L, U))
    assert Q(leaves[0]["left"]) == L and Q(leaves[-1]["right"]) == U
    assert all(x["right"] == y["left"] for x, y in zip(leaves, leaves[1:]))
    order = {"up": 0, "concave": 1, "down": 2}
    sequence = [order[v["conclusion"]] for v in leaves]
    # The concave leaves must form one contiguous subinterval.
    assert sequence == sorted(sequence) and set(sequence) == {0, 1, 2}
    lo = min(Q(v["left"]) for v in leaves if v["conclusion"] == "concave")
    hi = max(Q(v["right"]) for v in leaves if v["conclusion"] == "concave")
    assert jet(lo, lo)[1] > 0 and jet(hi, hi)[1] < 0
    for _ in range(64):
        mid = (lo+hi)/2
        derivative = jet(mid, mid)[1]
        if derivative > 0:
            lo = mid
        elif derivative < 0:
            hi = mid
        else:
            raise ArithmeticError("zero undecided")
    top = jet(lo, hi)
    assert top[0] > rational(L) and top[0] > rational(12*U/(U-2)**2)
    assert 2*top[2] < 0
    anchors = []
    for a in [Q(1, 10), Q(1, 2), Q(1), Q(2), Q(3), Q(5), Q(10), Q(100)]:
        v = evaluate(rational(a))/rational(a)
        assert v > 0 and v < 1
        anchors.append(dict(period=str(a), fraction=v.str(20)))
    data = dict(bits=ctx.prec, leaves=len(leaves), depth=max(x["depth"] for x in leaves),
                left=str(lo), right=str(hi), maximizer=arb(rational((lo+hi)/2),
                rational((hi-lo)/2)).str(18), maximum=top[0].str(17),
                fraction=(top[0]/arb(rational((lo+hi)/2), rational((hi-lo)/2))).str(16),
                low_derivative=jet(lo, lo)[1].str(10), high_derivative=jet(hi, hi)[1].str(10),
                second_derivative=(2*top[2]).str(13), samples=anchors)
    with Path("cover.csv").open("w", newline="", encoding="utf8") as f:
        w = csv.DictWriter(f, fieldnames=list(leaves[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(leaves)
    Path("certificate.json").write_bytes((json.dumps(data, indent=2, sort_keys=True)+"\n").encode())
    return data


if __name__ == "__main__":
    print(run())
