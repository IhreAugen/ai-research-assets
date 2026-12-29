"""Sharp-constant check for periodic timing and precision in the Brownian limit.

Part I verifies signs in the A.C. pieces of the inequality by exact polynomial
division and outward-rounded intervals. Part II implements the tridiagonal
Green function without the auxiliary piecewise function.
"""
from pathlib import Path
import json
from math import comb

import numpy as np
from flint import arb, ctx
from scipy.linalg import solve_banded
import sympy as sy


def transformed(c, lo, hi):
    """Ascending coefficients after x=(lo+hi*t)/(1+t), clearing the denominator."""
    n = len(c)-1
    arr = [arb(0) for _ in range(n+1)]
    for i, ci in enumerate(c):
        for j in range(i+1):
            for k in range(n-i+1):
                arr[j+k] += ci*comb(i, j)*lo**(i-j)*hi**j*comb(n-i, k)
    return arr


def check():
    ctx.prec = 154
    b, w, x, z = sy.symbols("b w x z")
    a0 = 3*b**2+18*b-5
    beta = 4*arb(6).sqrt()/3-3
    assert arb(26)/100 < beta < arb(27)/100
    p = beta.sqrt()
    out = {}
    # Reduce identities modulo the polynomial satisfied by b.
    def ident(f):
        num = sy.fraction(sy.cancel(f))[0]
        assert sy.rem(num, a0, b) == 0

    v = w*w
    j0 = 3+(1+3*b)/(b+3)
    j = j0-z
    C = -3*(b-1)*(3*b+1)/(b+3)
    ident(C-(6-18*b))
    L = 12*(5-v)*j-9*j*j+45*v-99-C
    L0 = (45-12*j0)*(v-b)
    ident(L.subs(z, 0)-L0)
    N = 5-b-(3*b+1)*v
    D = (b-v)*N/((b+3)*(1-v)**2)
    s = 3*w*(7-3*b-(3+b)*v)/N
    h = 3*(3*b+1)*(b+3)*(1-v)**2/N**2
    H = -w*h*D**2
    R = w*(3-v/b)/2
    Q = -24*(1-v)**2*(5-b-(3+b)*v)/N**2
    ident((s*w-1).subs(w**2, b))
    ident((1-v)*D.diff(w)+w*j0-(w+s)*D)
    ident((1-v)*H.diff(w)-2*w*H-Q*D**2+L0)
    # Quadratic, linear, constant terms of the Hamiltonian for s*z^2+H.
    ident(-9+(1-v)*s.diff(w)+s**2-Q)
    ident(-12*(5-v)+18*j0-2*w*j0*s+2*Q*D)
    # The added term R*(z-D)^2 has zero first-order contribution at z=D
    # by the checked identity for (1-v)*D'. Only the quadratic changes.
    Q1 = Q+(1-v)*R.diff(w)+2*s*R+R**2
    E = 2*L0-Q*D**2-4*H*w*j0/D+4*H**2/D**2
    # Verify each reduced polynomial is positive. Denominators are explicit.
    def record(name, coefficients):
        assert all(c.is_finite() and c > 0 for c in coefficients), (name, coefficients)
        out[name] = [c.str(11) for c in coefficients]

    def interior(name, expr, divisor=1):
        num, den = sy.fraction(sy.cancel(expr))
        assert not den.has(w, b), den
        poly = sy.Poly(num, w)
        assert all(poly.nth(i) == 0 for i in range(1, poly.degree()+1, 2))
        P = sy.Poly(sum(poly.nth(2*i)*x**i for i in range(1+poly.degree()//2)), x)
        if divisor != 1:
            P, rem = sy.div(P, sy.Poly(divisor, x))
            ident(rem.as_expr())
        coefficients = []
        for ci in P.all_coeffs()[::-1]:
            val = arb(0)
            for y in sy.Poly(ci, b).all_coeffs():
                val = val*beta+int(y.p)/arb(int(y.q))
            coefficients.append(val/int(den))
        record(name, transformed(coefficients, arb(0), arb(27)/100))

    interior("sprime_minus_4h", (s.diff(w)-4*h)*N**2)
    interior("minus_Q1", -Q1*4*b*b*N**2)
    interior("minus_endpoint", -E*(b+3)**2*(1-v)**2*N**2, (x-b)**2)
    # Exterior. K and B are the constant and linear terms in y=z+(w-p)/2.
    A = 1/p+p
    jstar = 3+(1+3*beta)/(3+beta)
    assert A < 3 and arb(35)/10 < jstar < arb(36)/10
    # K = (w-p)*k(w).
    k = [(45-12*jstar)*p+(60-18*jstar)/2+9*p/4, 45-12*jstar-9*arb(1)/4, arb(-6)]
    B = [-60+18*(jstar-p/2)+A, 9-2*A*(jstar-p/2), 12-2*A]
    K = [-p*k[0], k[0]-p*k[1], k[1]-p*k[2], k[2], arb(0)]
    det = [4*(9-A*A)*e for e in K]
    for i, u in enumerate(B):
        for j, t in enumerate(B):
            det[i+j] += u*t
    mid = arb(57)/100
    record("minus_k", transformed([-c for c in k], p, arb(1)))
    record("minus_B", transformed([-c for c in B], p, mid))
    record("negative_discriminant", transformed([-c for c in det], mid, arb(1)))
    return dict(bits=ctx.prec, gain=(60-24*arb(6).sqrt()).str(23),
                beta=beta.str(20), ascending_transformed_coefficients=out)


def periodic(gaps, precisions, pad=48):
    """Limit gain. p[i] is the precision at the START of gap i.

    Truncate the Green function far from the central period for evaluation
    only. The theorem uses the exact doubly infinite matrix, with no cutoff.
    """
    gaps, precisions = map(lambda t: np.asarray(t, float), (gaps, precisions))
    if (gaps.ndim != 1 or gaps.shape != precisions.shape or not len(gaps)
            or np.min(gaps) <= 0 or np.min(precisions) <= 0 or pad < 1):
        raise ValueError("positive gaps and precisions, one per frame")
    n = len(gaps)
    a = np.tile(gaps, 2*pad+1)
    v = 1/np.tile(precisions, 2*pad+1)
    mat = np.zeros((3, len(a)))
    mat[0, 1:] = mat[2, :-1] = -v[1:]
    mat[1] = 2*a+v+np.roll(v, -1)
    unit = np.zeros((len(a), n))
    unit[n*pad:n*(pad+1)] = np.eye(n)
    G = solve_banded((1, 1), mat, unit)
    return float(48*(a @ G**3 @ gaps)/precisions.sum())


def run():
    out = check()
    Path("periodic.json").write_bytes((json.dumps(out, indent=2, sort_keys=True)+"\n").encode())
    return out


if __name__ == "__main__":
    print(run())
