"""Complex-ball check of noisy cameras via a three-pole expression.

The expression below is used away from coincident poles. At degeneracies
use optics.py, or take the analytic limit of the combined residues.
"""
from pathlib import Path
import json
from itertools import combinations_with_replacement as triples
from flint import acb, acb_series, arb, ctx


def camera(a, lam, kind="pair"):
    """a and lam are complex balls or power series with real arguments.
    kind: 'pair' (complex), 'left' (negative inside), 'right' (positive inside).
    """
    z = (-a).exp()
    g = 1-z
    r2 = lam/a
    A = 2*z*r2
    B = 2*a*z-1+z*z+r2*g*g
    C = a*g*g
    disc = B*B-4*A*C
    rad = acb(0, 1)*(-disc).sqrt() if kind == "pair" else disc.sqrt()
    roots = [(-B+rad)/(2*A), (-B-rad)/(2*A)]
    modes = [(z, 1/z, (0, 1, 0))]
    for t in roots:
        y = 1-t
        if kind == "pair":
            # Principal square root in x=1/(y+sqrt(y^2-1)), chosen by |x|<1.
            branch = (y*y-1).sqrt()
            z0 = y[0] if isinstance(y, acb_series) else y
            if z0.real < 0:
                branch = -branch
        elif kind in ("left", "right"):
            branch = (y*y-1).sqrt() * (-1 if kind == "left" else 1)
        else:
            raise ValueError("unknown root type")
        x = 1/(y+branch)
        test = x[0] if isinstance(x, acb_series) else x
        if not (0 < abs(test) < 1):
            raise ArithmeticError("undecided or singular pole")
        # Residue divided by x. Basis 1, exp(t-a), exp(-t).
        weight = (g*g+2*z*t)*x/((B+2*A*t)*(1-x*x))
        modes.append((x, weight, (2, (1-x)/(x-z), (x-1)/(1-z*x))))
    # Moments of exponentials on one cell. Their product at each time is z.
    m1, m2, m3 = g/a, (1-z*z)/(2*a), (1-z**3)/(3*a)

    def moment(U, V, W):
        pairs = [(U, V, W), (V, W, U), (W, U, V)]
        avg = U[0]*V[0]*W[0]+m3*(U[1]*V[1]*W[1]+U[2]*V[2]*W[2])
        for c, d, e in pairs:
            avg += c[0]*(d[0]*(e[1]+e[2])*m1+(d[1]*e[1]+d[2]*e[2])*m2
                         +(d[1]*e[2]+d[2]*e[1])*z)
            avg += (c[1]*d[1]*e[2]+c[2]*d[2]*e[1])*z*m1
        return avg

    value = 0
    for i, j, k in triples(range(3), 3):
        x, h, U = modes[i]
        y, l, V = modes[j]
        w, b, W = modes[k]
        perm = 1 if i == k else 3 if i == j or j == k else 6
        q = x*y*w
        value += perm*h*l*b*moment(U, V, W)**2*(1+q)/(1-q)
    return 3*a*value/2


def dense(lam):
    s = (1+2*(2/lam).sqrt()).sqrt()
    return 1-(315*s**5+188*s**4-518*s**3+48*s*s+139*s-28)/(
        s*s*(5*s*s-1)*(s*s+4*s+7)*(2*s*s+2*s-1))


def jet(a, lam, da=1, dl=0, kind="pair"):
    def var(q, v):
        return acb_series([acb(q), acb(v)], prec=3)
    p, q = var(a, da), var(lam, dl)
    e = camera(p, q, kind)-dense(q)
    assert all(e[i].imag.contains(0) and e[i].real.is_finite() for i in range(3))
    return e[0].real, e[1].real, 2*e[2].real

def run():
    ctx.prec, ctx.cap = 196, 5
    a = arb("2.90915637758414577665271831403476")
    lam = arb("4.07743072578384212234119682527320")
    h = arb(2)**-59
    box_a, box_l = a+arb(0, h), lam+arb(0, h)
    f0, da0, _ = jet(a, lam)
    _, da, daa = jet(box_a, box_l)
    _, dl, dll = jet(box_a, box_l, 0, 1)
    dal = (jet(box_a, box_l, 1, 1)[2]-daa-dll)/2
    # At fixed lambda the maximum in the box is strictly interior.
    # At fixed a the advantage increases, crossing from negative to positive.
    assert -daa > abs(dal)+abs(da0)/h
    assert dl > abs(da)+abs(f0)/h
    report = dict(bits=ctx.prec, radius="2^-59",
                  period_center=a.str(35), lambda_center=lam.str(35),
                  period=box_a.str(19), intensity=box_l.str(19),
                  fraction=dense(box_l).str(16),
                  center_value=f0.str(6), center_da=da0.str(6),
                  box_da=da.str(8), box_dl=dl.str(8),
                  box_daa=daa.str(8), box_dal=dal.str(8),
                  scope="unique crossing of a local peak in this box only")
    points = []
    for u, v, kind in [(1, 1, "pair"), (3, 5, "pair"), (1, 10, "right"),
                       (10, 5, "left"), (10, 100, "right")]:
        y = camera(acb(u), acb(v), kind)
        d = y.real-dense(arb(v))
        assert y.imag.contains(0) and y.real > 0 and y.real < 1
        if u == 3 and v == 5 or u == 10 and v == 100:
            assert d > 0
        else:
            assert d < 0
        points.append(dict(a=u, lam=v, kind=kind, fraction=y.real.str(19),
                           difference=d.str(15)))
    report["examples"] = points
    Path("crossing.json").write_bytes((json.dumps(report, indent=2, sort_keys=True)+"\n").encode())
    return report


if __name__ == "__main__":
    print(run())
