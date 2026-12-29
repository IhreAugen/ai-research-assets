"""Global switch for a regular instantaneous camera, using Arb intervals.

Run this file directly or as part of verify.py, without -O. No precomputed
coefficients or sampled sign decisions are inputs. Read the appendix in
camera_proofs.tex for the analytic bounds used here.
"""

import csv
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from flint import arb, acb, arb_mat, ctx

import certify
import poles
from confluent import bound, camera, dense, square


D, T = Q(142102, 100000), Q(7, 5)
G, H = Q(39, 20), Q(43, 20)
XS = [Q(0), Q(1, 64), Q(3, 64), Q(9, 64), Q(27, 64), Q(1), T, D]
YS = [Q(0), Q(1, 8), Q(3, 8), Q(9, 8), G, H, Q(13, 4), Q(5)]
CLEAN = XS[:-2] + [Q(8, 5)]
LATE = [D, Q(2), Q(4), Q(9)]
RD, RS = Q(1, 32), Q(1, 4)
LATE_S = Q(20472, 10000)
BITS = 224


def q(v):
    return arb(v.numerator) / v.denominator


def pieces(lst):
    assert all(x < y for x, y in zip(lst, lst[1:]))
    return list(zip(lst, lst[1:]))


def strips():
    """Test the complex strips, including their common corner."""
    r, t = q(RD), q(RS)
    upper_d = upper_s = arb(0)
    for k in range(64):
        # Exactly dyadic, covering [0,5] in s and [0,1.5] in d.
        w = arb(2*k+1, 1)/128
        upper_d = upper_d.max(bound(square(r), acb(5*w)))
        upper_s = upper_s.max(bound(acb(3*w/2), square(t)))
    corner = bound(square(r), square(t))
    clean = bound(square(r), acb(5), g=0)
    assert upper_d < 10**12 and upper_s < 10**12 and clean < 10**12 and corner < 10
    return {k: z.str(9) for k, z in dict(d=upper_d, s=upper_s, corner=corner, clean=clean).items()}


def sector(pair, axis):
    """Return a Bernstein ellipse parameter. Verify its geometry exactly."""
    left, right = pair
    if not left:
        radius = RD if axis == 0 else RS
        assert right*(2 + Q(5) + Q(1, 5))/4 < radius
        return Q(5)
    mid, w = (left+right)/2, (right-left)/2
    for r in (Q(64), Q(32), Q(16), Q(10), Q(8), Q(6), Q(5), Q(4),
              Q(7, 2), Q(3), Q(5, 2), Q(2), Q(3, 2)):
        u, v = (r + 1/r)/2, (r - 1/r)/2
        # sin^2(max arg(z)) = v^2 / ((mid/w)^2-1).
        cap = Q(3, 4) if axis == 0 else Q(3, 8)
        if mid > w*u and v*v < ((mid/w)**2-1)*cap:
            return r
    raise ArithmeticError("no ellipse")


def axis_bound(pair, axis, r):
    lo, hi = pair
    if lo:
        x = (lo+hi)/2 - (hi-lo)*(r+1/r)/4
        assert x > 0
        return Q(1024)/x**(3+axis)
    radius = RS if axis else RD
    return Q(10**12)/radius**(3+axis)


def tail(r, n, k=0):
    """Interpolation error per unit supremum, derivative k on [-1,1]."""
    ratio = Q(n+1, n)**(2*k)/r
    assert ratio < 1
    return 4*Q(n**(2*k), 1)/r**n/(1-ratio)


def count(M, r, scale=1):
    n = 12
    while scale*M*tail(r, n) > Q(1, 10**10):
        n += 1
    return n


@lru_cache(maxsize=None)
def grid(pair, n):
    mid = q(sum(pair)/2)
    w = q((pair[1]-pair[0])/2)
    return [mid + w*(arb(2*j+1)/(2*n)).cos_pi() for j in range(n)]


@lru_cache(maxsize=None)
def transform(n):
    """First-kind Chebyshev interpolation at n roots."""
    return arb_mat([[((arb(2*j+1)*i)/(2*n)).cos_pi() * (2 if i else 1)/n
                     for j in range(n)] for i in range(n)])


def plan(dx, sy):
    """Choose the first interpolation on the axis touching zero, if any.

    The second one needs a bound only at nodes of the first axis. The tuple
    ends in the combined error bound and the first interpolated variable.
    """
    r, t = sector(dx, 0), sector(sy, 1)
    if not dx[0] and not sy[0]:
        M = N = Q(10)/(RD**3*RS**4)
        n = count(M, r)
        m = count(N, t, 2*n)
    elif not sy[0]:
        N = axis_bound(sy, 1, t)/dx[0]**3
        m = count(N, t)
        off = sy[1]/(4*m**2)
        assert grid(sy, m)[-1] > q(off)
        M = axis_bound(dx, 0, r)/off**4
        n = count(M, r, 2*m)
        return r, t, M, N, n, m, 2*m*M*tail(r, n) + N*tail(t, m), "s"
    else:
        M = axis_bound(dx, 0, r)/sy[0]**4
        n = count(M, r)
        off = dx[0] or dx[1]/(4*n**2)
        assert grid(dx, n)[-1] > q(off)
        N = axis_bound(sy, 1, t)/off**3
        m = count(N, t, 2*n)
    return r, t, M, N, n, m, M*tail(r, n) + 2*n*N*tail(t, m), "d"


@lru_cache(maxsize=1024)
def cosines(angle, n):
    left, right = angle
    return [arb(q(k*(left+right)/2), q(k*(right-left)/2)).cos_pi() for k in range(n)]


def positive(coeff, error):
    """Cover the full angle rectangle by certified positive subrectangles."""
    n, m = coeff.nrows(), coeff.ncols()
    cutoff = arb(1)/10**16
    terms = []
    for i in range(n):
        for j in range(m):
            c = coeff[i, j]
            if c.abs_upper() < cutoff:
                error += c.abs_upper()
            else:
                terms.append((i, j, c))

    def visit(x, y, depth):
        a, b = cosines(x, n), cosines(y, m)
        gap = sum(c*a[i]*b[j] for i, j, c in terms) - error
        if gap > 0:
            return gap.lower(), 1, depth
        if depth >= 28:
            raise ArithmeticError(("unresolved subrectangle", x, y, gap))
        split_d = m == 1 or depth % 2 == 0
        l, r = x if split_d else y
        children = ((l, (l+r)/2), ((l+r)/2, r))
        (lb, c1, h1), (rb, c2, h2) = [
            visit(z, y, depth+1) if split_d else visit(x, z, depth+1) for z in children]
        return lb.min(rb), c1+c2, max(h1, h2)

    return visit((Q(0), Q(1)), (Q(0), Q(1)), 0)


def slopes(co, dx, sy, meta):
    """Lower bounds for -U_d and U_ss on the only box containing a tie."""
    r, t, M, N, n, m, _, _ = meta
    assert dx == (T, D) and sy == (G, H)
    # Both sets of bounds apply across the entire transverse real interval.
    e1 = M*tail(r, n, 1) + 2*n**3*N*tail(t, m)
    e2 = N*tail(t, m, 2) + 2*m**5*M*tail(r, n)
    a = -co[1, 0] - q(e1)
    b = 4*co[0, 2] - q(e2)
    for i in range(n):
        for j in range(m):
            c = co[i, j].abs_upper()
            if (i, j) != (1, 0):
                a -= i*i*c
            if (i, j) != (0, 2) and j >= 2:
                b -= j**4*c
    a /= q((dx[1]-dx[0])/2)
    b /= q(((sy[1]-sy[0])/2)**2)
    assert a > arb(12)/10**5 and b > arb(35)/10**6
    return dict(minus_d=a.lower().str(11), plus_ss=b.lower().str(11),
                scaled_d_error=q(e1).str(10), scaled_ss_error=q(e2).str(10))


def base_row(label, dx, r, M, n, e):
    return dict(region=label, d0=str(dx[0]), d1=str(dx[1]), s0="", s1="",
                rho_d=str(r), rho_s="", M_d=str(M), M_s="", n=n, m=1,
                first="d", remainder=q(e).str(10), lower="", leaves="", depth="")


def signed(row, coeff, e):
    lower, leaves, depth = positive(coeff, q(e))
    assert lower > 0
    row.update(lower=lower.str(10), leaves=leaves, depth=depth)
    return row


def rectangle(dx, sy):
    meta = plan(dx, sy)
    r, t, M, N, n, m, e, first = meta
    data = []
    for d in grid(dx, n):
        reference = dense(d)
        data.append([(reference-camera(d, s))/(d**3*s**4) for s in grid(sy, m)])
    co = transform(n) * arb_mat(data) * transform(m).transpose()
    row = base_row("earlier", dx, r, M, n, e)
    row.update(s0=str(sy[0]), s1=str(sy[1]), rho_s=str(t), M_s=str(N), m=m, first=first)
    if dx == (T, D) and sy == (G, H):
        row.update(region="tie")
        return row, slopes(co, dx, sy, meta)
    return signed(row, co, e), None


def univariate(dx, clean):
    r = sector(dx, 0)
    M = axis_bound(dx, 0, r) if clean else Q(1024)
    n = count(M, r, 1 if clean else 100)
    e = M*tail(r, n)
    data = []
    for d in grid(dx, n):
        if clean:
            v = certify.evaluate(5*d)/(5*d)
            assert (v-camera(d, arb(5), g=0)).contains(0)
            value = (dense(d)-v)/d**3
        else:
            value = camera(d, q(LATE_S))-dense(d)
        assert value.rel_accuracy_bits() >= 75
        data.append([value])
    row = base_row("clean" if clean else "later", dx, r, M, n, e)
    row.update(s0="5" if clean else str(LATE_S), s1="same")
    return signed(row, transform(n)*arb_mat(data), e)


def independent_tests():
    """Small pole separation, including both real sides and the collision."""
    points = [(1, 1, "pair"), (3, 5, "pair"), (1, 10, "right"),
              (10, 5, "left"), (10, 100, "right")]
    for a, lam, kind in points:
        d = arb(lam).sqrt().sqrt()
        value = camera(d, a/d)
        other = poles.camera(acb(a), acb(lam), kind)
        assert other.imag.contains(0) and (value-other.real).contains(0)
        assert value.rel_accuracy_bits() > 115 and other.real.rel_accuracy_bits() > 115
    # At fixed a, (B^2-4*A*C)=0 in the original w polynomial has two roots
    # in intensity. Check the two confluent evaluations using optics.py.
    from optics import ratio
    from math import sqrt
    a = arb(2)
    z = (-a).exp()
    c, f = 2*a*z-1+z*z, (1-z)**2
    roots = []
    for pm in (-1, 1):
        r2 = (4*a*z-c+pm*((4*a*z-c)**2-c*c).sqrt())/f
        assert r2 > 0 and ((c+r2*f)**2-8*z*r2*a*f).contains(0)
        d = (a*r2).sqrt().sqrt()
        value = camera(d, a/d)
        separate = ratio(2., sqrt(float(r2)))
        assert value.rel_accuracy_bits() > 140 and abs(float(value)-separate) < 1e-13
        roots.append(dict(a=2, intensity=(a*r2).str(17), fraction=value.str(17),
                          spectral=separate))
    return roots


def long_gap_check():
    """Cancellation test outside the interpolation boxes. Use extra precision."""
    from optics import ratio
    ctx.prec = 280
    value = camera(arb(6), arb(5))
    spectral = ratio(30., 36/30**.5)
    assert value.rel_accuracy_bits() > 85 and abs(float(value)-spectral) < 1e-14
    ctx.prec = BITS
    return dict(a=30, lam=1296, bits=280, accuracy_bits=value.rel_accuracy_bits(),
                fraction=value.str(18), spectral=spectral)


def run():
    if not __debug__:
        raise RuntimeError("interval checks require Python without optimization")
    # poles.run rechecks the small square independently of the rectangles.
    report = poles.run()
    a = arb(report["period"])
    d = arb(report["intensity"]).sqrt().sqrt()
    assert q(T) < d < q(D) and q(G) < a/d < q(H)
    assert q(D) < q(Q(3, 2)) and 0 < XS[1] and 0 < YS[1]
    assert XS[0] == YS[0] == CLEAN[0] == 0
    assert XS[-1] == LATE[0] == D and YS[-1] == 5
    assert CLEAN[-1] == Q(8, 5) and LATE[-1] == 9
    # certify.run proves the per-frame ceiling in the independent clean proof.
    clean_ceiling = arb(certify.run()["maximum"])
    ctx.prec = BITS
    grid.cache_clear()
    transform.cache_clear()
    cosines.cache_clear()
    assert clean_ceiling/8 < dense(q(D))
    tail_gain = Q(6, 5)*(1-Q(6, 81))**2
    assert tail_gain == Q(250, 243) > 1
    sides = strips()
    roots = independent_tests()
    stress = long_gap_check()
    rows = [univariate(x, True) for x in pieces(CLEAN)]
    rows += [univariate(x, False) for x in pieces(LATE)]
    local = None
    for dx, sy in product(pieces(XS), pieces(YS)):
        row, test = rectangle(dx, sy)
        if test:
            assert local is None
            local = test
        rows.append(row)
    assert local is not None and len(rows) == 58
    assert sum(r["region"] == "earlier" for r in rows) == 48
    with Path("switch_cover.csv").open("w", encoding="utf8", newline="") as f:
        out = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)
    summary = {t: dict(patches=sum(r["region"] == t for r in rows),
                       nodes=sum(r["n"]*r["m"] for r in rows if r["region"] == t),
                       leaves=sum(r["leaves"] or 0 for r in rows if r["region"] == t))
               for t in ("earlier", "tie", "clean", "later")}
    out = dict(bits=BITS, boxes=summary, tie=local, bounds_on_strips=sides,
               lambda_star=report["intensity"], a_star=report["period"],
               double_poles=roots, tail_ratio_lower=str(tail_gain), stress=stress,
               scope="Regular instantaneous cameras. The onset is global. "
                     "No uniqueness claim for the best positive gap above onset.")
    Path("switchpoint.json").write_bytes((json.dumps(out, indent=2, sort_keys=True)+"\n").encode())
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
