"""Exact checks, independent of the quadrature used for plotted data."""
from pathlib import Path
import json
import sympy as m


def confluent():
    """Check pole change of variable, normalization and scalar denominators."""
    s, d, y, t, g = m.symbols("s d y t g")
    a, z = s*d, (1-t)/(1+t)
    h, J = t/a, (a-2*t)/a**3
    A = 2*g+s**4*J
    B = s*s*(h*h+J)+2*g*d*d*h*h
    poly = A*y**4-B*y*y+h*h
    zeta, w = (1-s*y)/(1+s*y), -2*s*s*y*y/(1-s*s*y*y)
    r2 = g*d**4/a
    old = a*(1-z)**2+(2*a*z-1+z*z+r2*(1-z)**2)*w+2*z*r2*w*w
    factor = 4*a**3/((1+t)**2*(1-s*s*y*y)**2)
    assert m.cancel(old-poly*factor) == 0
    assert m.cancel(poly.subs(y, d*h)-2*h**3*(1-t**2)) == 0
    right, left = m.symbols("right left")
    W = (1-(right+left)/(1+z))/t**2
    new = 1+s*y*(right-left)/(1-z)-s*s*y*y*W
    old = 2+(1-zeta)/(zeta-z)*right+(zeta-1)/(1-z*zeta)*left
    scale = -2*t**2/(s*s*y*y-t**2)
    assert m.cancel(old-new*scale) == 0
    res = ((1-z)**2+2*z*w)*zeta*w.diff(y)/((1-zeta**2)*factor)
    assert m.cancel(res*scale**2-4*d*h**4/(y*y-d*d*h*h)) == 0
    # The products come in pairs under exchange of the two roots.
    x, y, z, u = m.symbols("x y z u")
    R, P = (x+y)/2, x*y
    pairs = [
        (2*z+x+u*z*z*x, P*(1+u*z*z)**2+4*R*z*(1+u*z*z)+4*z*z),
        (z+2*x+u*z*x*x, z*z*(1-u*P)**2+4*R*z*(1+u*P)+4*P+4*R*R*u*z*z),
        (x+y+z+u*z*x*y, ((1+u*P)*z+2*R)**2),
        (3*x+u*x**3, P*((3-u*P)**2+12*R**2*u)),
        (2*x+y+u*x*x*y, P*(1+P*u)**2+4*R**2*(2+P*u))]
    for f, f2 in pairs:
        assert m.expand(f*f.xreplace({x: y, y: x})-f2) == 0
    return [str(x) for x, _ in pairs]


def exact():
    p, q, s, t, u, w, x, k, b = m.symbols("p q s t u w x k b", positive=True)
    # D=(q exp(-qt)-p exp(-pt))/(q^2-p^2). Integrate on the half-line.
    J = [2/(s*(2*s+p*q+4)), (s+2*p*q+1)/(s*s*(s+1)*(2*s+4*p*q+1)),
         2/(3*s*s*(2*s*s+p*q))]
    # Use p+q=s, p*q=(s^2-1)/2. Check rational identities by polynomial remainder.
    for j, target in enumerate(J, start=1):
        expanded = sum(m.binomial(j, i)*q**i*(-p)**(j-i)/(3-j+i*q+(j-i)*p)
                       for i in range(j+1))/(q*q-p*p)**j
        num = m.fraction(m.cancel(expanded-target.subs(s, p+q)))[0]
        assert m.rem(num, p*p+q*q-1, p) == 0
    Fc = m.factor((1-9*J[0]+9*J[1]-3*J[2]).subs(p*q, (s*s-1)/2))
    den = s**2*(5*s*s-1)*(s*s+4*s+7)*(2*s*s+2*s-1)
    num = 315*s**5+188*s**4-518*s**3+48*s**2+139*s-28
    assert m.cancel(Fc-1+num/den) == 0
    assert m.cancel((Fc*den).subs(s, w+1)-w*w*(
        10*w**6+130*w**5+733*w**4+1953*w**3+2376*w*w+1152*w+144)) == 0
    slope = m.Poly(m.cancel(Fc.diff(s)*den**2/(s*(s-1))), s)
    assert slope.all_coeffs() == [9450, 48470, 83215, 21223, -91949, -67853,
                                  23965, 20893, -4913, -1421, 392]
    # Sums U_{2n}=sum_j (y+2*pi*j)^(-2n) via w=sin^2(y/2).
    def d2(f):
        return m.factor(w*(1-w)*f.diff(w, 2)+(m.Rational(1, 2)-w)*f.diff(w))

    U4 = d2(1/(4*w))/6
    U6 = d2(U4)/20
    integrand = m.factor(4*U4-(4*U6/(k+2*U4))**2)
    assert m.cancel(integrand.subs(k, 0) + m.Rational(1, 100)
                    -7/(75*(3-2*w))+1/(25*(3-2*w)**2)) == 0
    # t=cot(y/2), positive half-line. Coefficients in the partial fractions.
    A, B, E, G = 2160*k+9, 720*k+11, 16200*k**2+135*k+2, 5400*k**2+165*k+2
    W = 3*t**4+4*t*t+1+24*k
    assert m.cancel(integrand.subs(w, 1/(1+t*t))/(1+t*t)
                    -(A*t*t+B)/(180*W)+2*(E*t*t+G)/(225*W**2)) == 0
    ke = (3*x*x-1)/24
    M = 1/m.sqrt(12+18*x)
    C = m.factor(9*((A+B/x)*M/180
                    +2*(E*M.diff(x)+G*(M/x).diff(x))/(225*6*x)).subs(k, ke)/2)
    P = 4725*x**6+4725*x**5-315*x**4-1175*x**3-192*x*x-36*x-16
    assert m.simplify(C-m.sqrt(6)*P/(1600*x**3*(3*x+2)**m.Rational(3, 2))) == 0
    assert m.simplify(C.subs(x, m.sqrt(3)/3)-m.sqrt(3)/10+m.Rational(9, 200)) == 0
    # Strict inequality C(k)>D*k^(3/4) for every k>=0.
    poly = m.Poly(36*P**4-1600**4*x**12*(3*x+2)**6*63**4*ke**3/8192, x)
    origin = m.Rational(57, 100)
    assert origin**2 < m.Rational(1, 3)
    coefs = poly.set_domain(m.QQ).shift(origin).all_coeffs()
    assert len(coefs) == 23 and min(coefs) > 0
    # Strong-noise regular design. x is unrelated to the earlier substitution.
    h = (b-1)/(b+1)
    L = 12*(1+h**3)/(b**3*(1-h**3))
    gain = 1+(5*x-9)/(3*x*x+x)
    assert m.cancel((b*b-1)*L/4-gain.subs(x, b*b)) == 0
    assert m.cancel(gain.diff(x)*(3*x*x+x)**2+3*(5*x*x-18*x-3)) == 0
    star = (9+4*m.sqrt(6))/5
    assert m.simplify(gain.diff(x).subs(x, star)) == 0
    # Check the odd kernel normalization and kinetic variance across dimensions.
    d = m.symbols("d", integer=True, positive=True)
    assert m.simplify((d+2)*(d+4)-2*(d+2)**2+(d+2)**2-2*(d+2)) == 0
    return dict(positive_shift=str(origin), positive_power_order="descending",
                coefficients=[str(v) for v in coefs], C0=str(m.sqrt(3)/10-m.Rational(9, 200)),
                critical_x=str(star), gain=str(m.simplify(gain.subs(x, star))),
                dense=str(Fc), U4=str(U4), U6=str(U6), crossover=str(C),
                paired_factors=confluent())


def run():
    data = exact()
    Path("identities.json").write_bytes((json.dumps(data, indent=2, sort_keys=True)+"\n").encode())
    return data


if __name__ == "__main__":
    print(run())
