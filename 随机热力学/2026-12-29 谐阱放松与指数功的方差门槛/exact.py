"""Exact arithmetic for the example and interval certificates for T_n.

Only the standard library is needed. No floating-point sign decides a bound.
The rational witnesses for a shooting root are the two sides of its bracket.
All atanh calls are bounded by a finite sum with a geometric remainder.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path


def write(name, payload):
    Path(name).write_bytes((json.dumps(payload, indent=2, sort_keys=True,
                                      ensure_ascii=False, allow_nan=False) + "\n").encode("utf8"))


def rounded(x, digits=14, upper=False):
    n = x * 10**digits
    k = -((-n.numerator)//n.denominator) if upper else n.numerator//n.denominator
    return ("-" if k < 0 else "") + str(abs(k) // 10**digits) + "." + str(abs(k) % 10**digits).zfill(digits)


def interval(lo, hi, digits=14):
    return [rounded(lo, digits), rounded(hi, digits, True)]


def verify_mean():
    t = Q(41, 10)
    lo, hi = Q(1319, 10000), Q(132, 1000)
    # Stationarity of expected work with a=1, b=1/4.
    def score(g):
        return (1+g*t)**2 + 8*g*(1+g*t) - 4

    def k(s, g):
        return 1/(1+g*s)**2 - g/(1+g*s)

    assert score(lo) < 0 < score(hi)
    assert (1+t*hi)*hi < 1
    # Sign of 4(1+g*s)^3 d[(h+s/4) K]/ds is affine in s.
    for g in (lo, hi):
        for h in (Q(39, 40), Q(1)):
            for s in (0, t):
                assert 1-g-8*h*g+4*h*g**2+(4*h*g**3-g-g**2)*s < 0

    def pieces(n, product):
        terms = []
        for i in range(n):
            l, r = t*i/n, t*(i+1)/n
            above = (Q(39, 40)+(r if product else l)/4)*k(r, hi)-Q(3, 4)
            below = Q(3, 4)-(1+(l if product else r)/4)*k(l, lo)
            terms.append(max(above, below, Q(0)))
        bound = sum(x*x for x in terms)*t/n
        passed = bound > Q(1, 160)
        result = dict(n=n, lower=rounded(bound, 17), excludes_finiteness=passed)
        if n == 8 and product:
            result.update(deviation_lower=[str(x) for x in terms], exact_lower=str(bound))
        return result

    independent = [pieces(n, False) for n in (4, 8, 16, 24, 32, 64)]
    coupled = [pieces(n, True) for n in (4, 8)]
    assert [v["excludes_finiteness"] for v in independent] == [False]*5 + [True]
    assert [v["excludes_finiteness"] for v in coupled] == [False, True]
    return dict(mean_slope=[str(lo), str(hi)], scores=[str(score(lo)), str(score(hi))],
                necessary_strict_upper="1/160", separate_extrema=independent,
                product_extrema=coupled, optimum_M2_squared=str(t/(t-4)))


# All radii lie on a mesh of denominator M. A is the integer 2p-1=3.
M = 1 << 78
DIGITS = 120
SCALE = 1 << DIGITS
A = 3


@lru_cache(maxsize=16384)
def atanh_bounds(i):
    """Enclose SCALE*atanh(i/M) by integers. Up to 3/4 is enough here."""
    assert 0 <= i <= 3*M//4
    v, w = i*i, M*M
    low = high = 0
    term0 = term1 = SCALE*i//M
    for j in range(200):
        d = 2*j+1
        low += term0//d
        high += (term1+d-1)//d
        term0 = term0*v//w
        term1 = (term1*v+w-1)//w
        # Tail <= term1 / ((2*j+3)*(1-r*r)).
        if term1 <= 8:
            remden = (w-v)*(d+2)
            return low, high + (term1*w+remden-1)//remden
    raise ArithmeticError("insufficient terms")


@lru_cache(maxsize=32768)
def balance_bounds(i, sign):
    num = i*(A*i + sign*M)*SCALE
    den = M*M-i*i
    low, high = atanh_bounds(i)
    if sign == -1:
        low, high = -high, -low
    return num//den-high, (num+den-1)//den-low


@lru_cache(maxsize=16384)
def root_bracket(i):
    """Bracket the next radius. F_+(s_next) = F_-(s)."""
    lo, hi = 0, i
    l, h = balance_bounds(i, -1)
    assert balance_bounds(hi, 1)[0] > h > 0
    while hi - lo > 1:
        mid = (hi+lo)//2
        u, v = balance_bounds(mid, 1)
        if v < l:
            lo = mid
        elif u > h:
            hi = mid
        else:
            # Do not assign a sign when the integer intervals overlap.
            assert balance_bounds(mid-1, 1)[1] < l and balance_bounds(mid+1, 1)[0] > h
            return mid-1, mid+1
    return lo, hi


def shoot(i, count, side):
    r = [i]
    ratio = Q(1)
    for _ in range(count):
        nxt = root_bracket(r[-1])[side]
        ratio *= Q(A*M+nxt, A*M-r[-1])
        r.append(nxt)
    return r, ratio


SEEDS = {
    2: (168659628468496431489024, 168659628468496431497216),
    3: (115276548224802465360543, 115276548224802465366004),
    4: (87270038741526251659264, 87270038741526251667456),
    5: (70127869598616242814966, 70127869598616242821520),
    8: (44046267331718014803968, 44046267331718014812160),
    16: (22076144766217539510272, 22076144766217539518464),
    32: (11044751131957822980096, 11044751131957822988288),
}


def check_brackets(n, from_scratch=False):
    """Use monotonic shooting and a telescoping expression for total time."""
    lo, hi = M//(2*n), 3*M//(2*n)
    if not from_scratch:
        lo, hi = SEEDS[n]
    assert shoot(lo, n, 1)[1] < 2 < shoot(hi, n, 0)[1]
    while hi - lo > 1 << 13:
        mid = (hi+lo)//2
        if shoot(mid, n, 1)[1] < 2:
            lo = mid
        elif shoot(mid, n, 0)[1] > 2:
            hi = mid
        else:
            break
    assert 0 < lo < hi <= 3*M//4 and hi-lo < 1 << 18
    assert shoot(lo, n, 1)[1] < 2 < shoot(hi, n, 0)[1]
    rl, vlow = shoot(lo, n, 0)
    rh, vhigh = shoot(hi, n, 1)

    def h(i):
        return Q(4*M*M, M*M-i*i)

    tmin, tmax = 2*h(rl[-1])-h(hi), 2*h(rh[-1])-h(lo)
    assert (tmax-tmin) < Q(1, 10**16)
    assert vlow < 2 < vhigh and tmin > 4
    if n == 3:
        assert tmin > Q(41, 10)
    if n >= 4:
        assert tmax < Q(41, 10)
    rows = []
    xlo = xhi = Q(1)
    for j in range(n):
        kl, kh = (A-Q(rh[j], M))/(4*xhi), (A-Q(rl[j], M))/(4*xlo)
        tl = Q(atanh_bounds(rl[j])[0]+atanh_bounds(rl[j+1])[0], SCALE)/kh
        th = Q(atanh_bounds(rh[j])[1]+atanh_bounds(rh[j+1])[1], SCALE)/kl
        xlo *= Q(A*M+rl[j+1], A*M-rl[j])
        xhi *= Q(A*M+rh[j+1], A*M-rh[j])
        rows.append(dict(k=interval(kl, kh), tau=interval(tl, th),
                         x_end=interval(xlo, xhi)))
    return dict(n=n, time=interval(tmin, tmax, 16), first_radius_numerators=[lo, hi],
                last_radius_numerators=[rl[-1], rh[-1]], holds=rows)


RECIPE = [(Q(k, 1000), Q(t, 1000)) for k, t in
          ((678, 851), (565, 961), (476, 1078), (404, 1210))]


def finite_recipe():
    """Four strictly finite rational holds. Bound each exp(-2*k*tau).

    Monotonicity of x over each interval follows from beta < k*x < 1.
    x' > 0, so the scalar transition increases in x and decreases in exp.
    """
    rows = []
    # Store the physical durations, not just a list of boundary radii.
    recipe = RECIPE
    assert sum(t for k, t in recipe) == Q(41, 10)
    lo = hi = Q(1)
    for k, t in recipe:
        assert Q(1, 2) < k*lo <= k*hi < 1
        u = 2*k*t
        assert 0 < u < 2
        s = term = Q(1)
        for j in range(1, 35):
            term *= -u/j
            s += term
        el, eh = s - term*u/35, s
        assert 0 < el < eh < 1

        def end(x, e):
            y = k*x
            return (2*y-1+(1-y)*e)/(k*(2*y-1+2*(1-y)*e))

        def den(x, e):
            return 1 - (1/(k*x)-1)*(1-e)
        assert den(lo, el) > 0
        dlo, dhi = den(lo, el), den(hi, eh)
        lo, hi = end(lo, eh), end(hi, el)
        rows.append(dict(k=str(k), tau=str(t), x_end=interval(lo, hi),
                         amplitude_inverse_squared=interval(dlo, dhi, 17)))
    assert lo > 2
    # exp(2c) = product 1/D. Accumulate rational outward bounds.
    dl = dh = Q(1)
    for row in rows:
        u, v = map(Q, row["amplitude_inverse_squared"])
        dl *= u
        dh *= v
    m2_lo = Q(1, 16)/dh/(Q(1, 2)-1/hi)
    m2_hi = Q(1, 16)/dl/(Q(1, 2)-1/lo)
    assert m2_lo > 41
    return dict(holds=rows, x_end=interval(lo, hi), M2_squared=interval(m2_lo, m2_hi, 9))


def run(from_scratch=False):
    bounds = [check_brackets(n, from_scratch) for n in (2, 3, 4, 5, 8, 16, 32)]
    # Double quench, one hold. Partial integration fails while the final
    # determinant is positive. A longer hold makes it negative.
    det = 1-Q(9, 2)*(1-Q(9, 10))
    assert det == Q(11, 20)
    data = dict(case=dict(a=1, b="1/4", order=2), mean=verify_mean(),
                radii_denominator=M, atanh_scale=SCALE, boundary=bounds,
                strict_four=finite_recipe(), double_quench_M2_squared=str(1/det))
    write("exact.json", data)
    return data


if __name__ == "__main__":
    import sys
    print([row["time"] for row in run("--search" in sys.argv)["boundary"]])
