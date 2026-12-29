"""Symbolic expansion and high-precision checks of the switching penalty."""
import mpmath as mp
import sympy as sp

from steps import design


def expand():
    a, b, c, z, y = sp.symbols("a b c z y")
    # t is the cube-root midpoint, z the relative half-width.
    # x/t^3 is uniform between (1-z)^3 and (1+z)^3 in this integral.
    x = 1 + 3*z**2 + (3*z+z**3)*y
    e = sp.expand((1+b*z**2+c*z**4)*x-1)

    def truncate(expr):
        x = sp.expand(expr)
        return sp.expand(sum(x.coeff(z, i)*z**i for i in range(7)))

    def average(expr):
        return sp.expand(sum(expr.coeff(y, i)/(i+1) for i in range(0, 7, 2)))

    power, out = 1, 0
    for j in range(1, 4):
        power = truncate(power*e*e)
        out += power*a**(2*j)
    g = average(truncate(out*(3+z**2)))
    bstar, = sp.solve(g.coeff(z, 4).diff(b), b)
    assert bstar == -6 and g.coeff(z, 4).diff(b, 2) == 6*a**2
    vals = [sp.factor(g.coeff(z, i).subs(b, bstar)/2**i) for i in (2, 4, 6)]
    assert all(c not in v.free_symbols for v in vals)
    assert sp.simplify(vals[0]-9*a**2/4) == 0
    assert sp.simplify(vals[1]-9*a**2*(27*a**2-40)/80) == 0
    special = sp.factor(vals[-1].subs(a**2, sp.Rational(40, 27)))
    assert special == sp.Rational(170, 21)
    # Direct stationarity: differentiate in k before substituting the minimizer.
    grad = sp.expand(average(truncate(x*(e+2*a**2*e**3))))
    assert sp.simplify(grad.coeff(z, 2) - (b+6)) == 0
    return dict(variable="a=2p-1", relative_stiffness_z2=str(bstar),
                coefficients=list(map(str, vals)), special_z6=str(special))


def stationary(n, p, x0=1, target=2):
    """Newton solve in *one* unknown with recursively propagated derivative.

    The returned times are numerical observations. See exact.py for enclosures.
    """
    a = 2*p-1
    r0 = mp.mpf(design(x0, target, float(p), n).radii[0])
    x0, target = mp.mpf(x0), mp.mpf(target)

    def fun(t, sign):
        return t*(a*t+sign)/(1-t*t) - sign*mp.atanh(t)

    def df(t, sign):
        return 2*t*(a+sign*t)/(1-t*t)**2

    for _ in range(6):
        x = x0
        dr, slope, r = 1, 0, r0
        time = 0
        for i in range(n):
            s = r
            value = fun(r, -1)
            for _ in range(22):
                delta = (fun(s, 1)-value)/df(s, 1)
                s -= delta
                if abs(delta) < mp.eps**mp.mpf(".8"):
                    break
            assert abs(fun(s, 1)-value) < mp.sqrt(mp.eps)
            ds = dr*df(r, -1)/df(s, 1)
            slope += ds/(a+s)+dr/(a-r)
            time += (mp.atanh(r)+mp.atanh(s))*2*p*x/(a-r)
            x *= (a+s)/(a-r)
            r, dr = s, ds
        if abs(x-target) < mp.sqrt(mp.eps):
            assert abs(time-2*p*(x/(1-r*r)-x0/(1-r0*r0))) < mp.sqrt(mp.eps)
            return time
        r0 -= mp.log(x/target)/slope
    raise ArithmeticError("shooting residual")


def scan():
    with mp.workdps(50):
        w = mp.root(2, 3)
        for name, p in [("negative", mp.mpf("1.04")),
                        ("exception", (1+mp.sqrt(mp.mpf(40)/27))/2),
                        ("positive", mp.mpf(2))]:
            a = 2*p-1
            c2 = 2*p*9*a*a/4*(w-1)**3
            c4 = 2*p*9*a*a*(27*a*a-40)/80*(w-1)**5/w
            if name == "exception":
                assert abs(c4) < mp.eps
                c4 = mp.mpf(0)
            c = 3*a*a*(3645*a**4-6993*a*a+6440)/2240
            a0, b0 = 9*a*a/4, 9*a*a*(27*a*a-40)/80
            i4, i2 = (1-1/w**3)/3, 1-1/w
            c6 = 2*p*(w-1)**6*((c-b0/4)*i4 - 4*b0*b0/(3*a0)*(i4-i2*i2/(w-1)))
            for n in (4, 8, 16, 32, 64, 128):
                t = stationary(n, p)
                d2 = (t-2*p)*n**2
                d4 = (d2-c2)*n**2
                d6 = (d4-c4)*n**2
                if n == 128:
                    assert abs(d4-c4) < mp.mpf("0.0001")
                    assert abs(d6/c6-1) < mp.mpf("0.0001")
                yield dict(regime=name, p=mp.nstr(p, 32), n=n, time=mp.nstr(t, 32),
                           scaled2=mp.nstr(d2, 18), predicted2=mp.nstr(c2, 18),
                           scaled4=mp.nstr(d4, 18), predicted4=mp.nstr(c4, 18),
                           scaled6=mp.nstr(d6, 18),
                           predicted6=mp.nstr(c6, 18))


if __name__ == "__main__":
    print(expand())
    for row in scan():
        if row["n"] == 128:
            print(row)
