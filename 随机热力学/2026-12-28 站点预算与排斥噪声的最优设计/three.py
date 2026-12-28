"""Exact proof for the first three site budgets. SymPy only."""
from itertools import product
from math import comb
from pathlib import Path
import json
import sympy as s

Q = s.Rational
a, b, c, d, x, y, z, t, u, v = s.symbols("a b c d x y z t u v")


def bernstein(polynomial, variables):
    """Transform power coefficients separately along each coordinate."""
    poly = s.Poly(polynomial, *variables, domain="QQ")
    degrees = poly.degree_list()
    co = dict(poly.terms())
    for j, n in enumerate(degrees):
        out = {}
        for k, r in co.items():
            for m in range(k[j], n+1):
                key = k[:j]+(m,)+k[j+1:]
                out[key] = out.get(key, 0)+r*Q(comb(m, k[j]), comb(n, k[j]))
        co = out
    values = [co.get(k, 0) for k in product(*(range(d+1) for d in degrees))]
    return degrees, values


def main():
    # An exact variational calculation in the three free face variables.
    E = (a**3+b**3+c**3+d**3)/3+a*(x*x+(y-x)**2)+b*(z-b)**2
    E += c*(b-x)**2+d*((z-y)**2+(b+c-z)**2)
    faces = s.solve([s.diff(E, q) for q in (x, y, z)], (x, y, z), dict=True)[0]
    den = 3*(a*a*b+2*a*a*d+a*b*c+2*a*b*d+2*a*c*d+2*a*d*d+b*c*d+c*d*d)
    val = s.cancel(E.subs(faces))
    num = s.cancel(den*val)
    assert s.denom(num) == 1 and s.Poly(num, a, b, c, d).total_degree() == 6
    assert s.expand(s.det(s.hessian(E, (x,y,z)))*3/8-den) == 0
    symmetric = {a: t+u, b: Q(1,2)-t+v, c: Q(1,2)-t-v, d: t-u}
    P, R = (s.expand(h.subs(symmetric, simultaneous=True)) for h in (num, den))
    H = (48*t**3-24*t**2+2*t+1)/(12*(2*t+1))
    assert s.cancel((P-R*H).subs({u:0,v:0})) == 0
    assert s.cancel(s.diff(H,t)-4*t*(4*t*t+2*t-1)/(2*t+1)**2) == 0
    D = s.Poly(s.cancel((4*t+2)*(P-R*H)), u, v)
    assert {i+j for (i,j),r in D.terms()} == {2,4}
    A, B, C = [D.coeff_monomial(m) for m in (u*u, u*v, v*v)]
    assert s.expand(A-3*t*(2*t+1)*(6*t-1)) == 0
    assert s.expand(4*A*C-B**2-72*t*t*(1-2*t)*(40*t**3+12*t*t+2*t-1)) == 0
    assert (40*t**3+12*t*t+2*t-1).subs(t,Q(1,5)) > 0
    opt_t = (s.sqrt(5)-1)/4
    best = 6-5*s.sqrt(5)/2
    assert s.simplify(2*H.subs(t,opt_t)+Q(1,3)-best) == 0
    bound = Q(383, 10000)
    assert 2*bound+Q(1,3) > best
    cases = [
        ("small_contacts", (t,u,v),
         {a:2*t*u/5, d:2*t*(1-u)/5, b:(1-2*t/5)*v, c:(1-2*t/5)*(1-v)}),
        ("zero_middle", (t,u), {a:t*u, d:t*(1-u), b:0, c:1-t}),
        ("zero_contact", (t,u), {d:t, a:0, b:(1-t)*u, c:(1-t)*(1-u)})]
    results = {}
    for label, variables, substitution in cases:
        base = s.expand((num-bound*den).subs(substitution, simultaneous=True))
        values = []
        for shifts in product((0,1), repeat=len(variables)):
            shift = {k:(k+j)/2 for k,j in zip(variables,shifts)}
            degrees, coef = bernstein(base.subs(shift, simultaneous=True), variables)
            assert min(coef) >= 0
            values.extend(coef)
        results[label] = dict(degrees=list(map(int, degrees)), boxes=2**len(variables),
                              count=len(values), zero=sum(int(x == 0) for x in values),
                              minimum_positive=str(min(x for x in values if x>0)))
    # A zero determinant forces at most two positive resistances.
    # Then the local term sum r_i^3/3 alone is at least 1/12.
    for mask in product((0,1), repeat=4):
        if den.subs(dict(zip((a,b,c,d), mask))) == 0:
            assert sum(mask) <= 2
    # Budget two. At fixed middle b and u=(a-c)/2, the minimum is at u=0
    # for b<1/2 and at a contact boundary for b>=1/2.
    E2 = (a**3+b**3+c**3)/3+a*c*b*b/(a+c)
    R2 = s.cancel(E2.subs({a:(1-b)/2+u, c:(1-b)/2-u}))
    H2 = R2.subs(u,0)
    assert s.cancel(R2-H2-u*u*(1-2*b)/(1-b)) == 0
    assert s.factor(s.diff(H2,b)-(b-Q(1,4))) == 0
    assert H2.subs(b,Q(1,4))*2+Q(1,3) == Q(7,16)
    report = dict(half_excess_cut=str(bound), bernstein=results, F1="1/2", F2="7/16",
                  F3=str(best), endpoint_drop=str(opt_t))
    print(report)
    (Path(__file__).resolve().parent/"small.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
