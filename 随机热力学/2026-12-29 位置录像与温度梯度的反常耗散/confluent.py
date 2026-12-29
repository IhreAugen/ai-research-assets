"""Regular-camera information without division by a pole separation.

d = lambda**(1/4), s = a/d. The letters apply only to this computation,
not to the dimension of the kinetic process. All arguments are Arb balls.
See the appendix on global switching in camera_proofs.tex.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial

from flint import acb, arb


@lru_cache(maxsize=None)
def multiplication(n):
    """Product in the basis of elementary symmetric functions of n signs.

    Each sign variable squares to K. A subset is encoded as an n-bit mask.
    Count contributions to the monomial with the first k bits set. Symmetry
    gives this same coefficient for every monomial of degree k.
    """
    tables = [Counter() for _ in range(n + 1)]
    for i, j in product(range(1 << n), repeat=2):
        k = i ^ j
        if k & (k + 1) == 0:
            tables[k.bit_count()][i.bit_count(), j.bit_count(), (i & j).bit_count()] += 1
    return tables


class Sym:
    """A symmetric multi-affine polynomial, reduced using X_i^2 = K."""

    def __init__(self, coeff, K):
        self.c, self.K = coeff, K

    def __add__(self, other):
        if isinstance(other, Sym):
            return Sym([x + y for x, y in zip(self.c, other.c, strict=True)], self.K)
        return Sym([self.c[0] + other] + self.c[1:], self.K)

    __radd__ = __add__

    def __neg__(self):
        return Sym([-x for x in self.c], self.K)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Sym):
            return Sym([v * other for v in self.c], self.K)
        n = len(self.c) - 1
        powers = [1, self.K]
        for _ in range(2, n + 1):
            powers.append(powers[-1] * self.K)
        return Sym([sum(self.c[i] * other.c[j] * powers[k] * m
                        for (i, j, k), m in table.items())
                    for table in multiplication(n)], self.K)

    __rmul__ = __mul__

    def __pow__(self, k):
        assert k == 2
        return self * self

    def inverse(self, reciprocal=None):
        """Rationalize by reflecting every sign and then the even factor.

        For a complex box an enclosure of the reciprocal of the final
        scalar denominator can be supplied separately.
        """
        n = len(self.c) - 1
        neg = Sym([(-1)**j * a for j, a in enumerate(self.c)], self.K)
        even = (self * neg).c
        p = even[0]
        if n == 1:
            return neg * (1/p if reciprocal is None else reciprocal)
        q = even[2]
        c = 1 if n == 2 else 3
        if reciprocal is None:
            reciprocal = 1 / ((p + c*q*self.K) * (p - q*self.K))
        return neg * Sym([p + (c-1)*q*self.K, 0, -q] + [0]*(n-2), self.K) * reciprocal


def elementary(n, R, z, K):
    """Elementary functions of R+X_1, ..., R+X_n and 3-n copies of z."""
    out = []
    for j in (1, 2, 3):
        co = [0] * (n + 1)
        for i in range(min(n, j) + 1):
            co[i] = sum(comb(n-i, k) * comb(3-n, j-i-k) * R**k * z**(j-i-k)
                        for k in range(j-i+1))
        out.append(Sym(co, K))
    return out


def combine(d, s, h, J, W1, W2, W3, raw, g=1, reciprocals=(None, None, None)):
    """Sum the four classes of ordered triples. g*d**4 is the intensity.

    Wj is the jth moment of the even cell shape W. raw is the term in
    which the three indices are all zero. The result is a fraction.
    """
    u = s*s
    t2 = (d*s*h)**2
    A = 2*g + u*u*J
    B = u*(h*h + J) + 2*g*d*d*h*h
    root = A.sqrt()
    P = h/root
    L = (B/A + 2*P).sqrt()
    R, z = L/2, d*h
    K = R*R - P
    beta = 1/(1-t2)
    # The two moving poles use weights (b0+b1*X_i)/(2*X_i).
    # Summing in each slot extracts its linear coefficient even at K=0.
    b = d*root*beta/L
    b0 = b*R*(R*R + 3*K - z*z)
    b1 = -b*(3*R*R + K - z*z)
    V2 = 1 - 2*W1 + t2*W2
    WV = W1 - 2*W2 + t2*W3
    res = 0
    for n in (1, 2, 3):
        e1, e2, e3 = elementary(n, R, z, K)
        mean = (1 - (e1**2 - 2*e2)*(u*W1) + (e2**2 - 2*e1*e3)*(u*u*W2)
                - e3**2*(u*u*u*W3) + e2*(u*V2) - (e1*e3)*(u*u*WV))
        weight = Sym([b0**(n-j)*b1**j for j in range(n+1)], K)
        term = weight * mean**2 * (1 + e2*u) * (e1 + e3*u).inverse(reciprocals[n-1])
        res += comb(3, n) * beta**(3-n) * term.c[n]
    return raw + 3*d*res/2


def camera(d, s, g=1):
    """For positive real d, s. Use g=0 for the clean camera."""
    assert d > 0 and s > 0 and g in (0, 1)
    a = s*d
    t = (a/2).tanh()
    h = t/a
    J = (1 - 2*h)/(a*a)
    t2 = t*t
    u1, u2, u3 = 2*h, h + (1-t2)/2, 2*h*(1-2*t2/3)
    W1 = (1-u1)/t2
    W2 = (1-2*u1+u2)/(t2*t2)
    W3 = (1-3*u1+3*u2-u3)/(t2**3)
    raw = (3*a).sinh()/(3*a)
    return combine(d, s, h, J, W1, W2, W3, raw, g)


def dense(d):
    """F_c(d**4), including the analytic continuation to d=0."""
    v = d*d + 2*arb(2).sqrt()
    assert v.real > 0
    v = v.sqrt()
    top = 315*v**5 + 188*v**4*d - 518*v**3*d**2 + 48*v**2*d**3 + 139*v*d**4 - 28*d**5
    bottom = v**2*(5*v**2-d**2)*(v**2+4*d*v+7*d**2)*(2*v**2+2*d*v-d**2)
    assert not bottom.contains(0)
    return 1 - d**3*top/bottom


def square(radius):
    """A complex box enclosing the closed disc of the given radius."""
    t = arb(0, radius)
    return acb(t, t)


def small_cell(d, s):
    """Enclosures without division by a at |a/2| < 0.27."""
    x = s*d/2
    assert x.abs_upper() < arb(27)/100
    xx = x*x

    def polynomial(k):
        # cosh(x), sinh(x)/x, (cosh(x)-sinh(x)/x)/x^2 respectively.
        # The tail is bounded by 2*(27/100)^14/14! < 2^-60.
        z = acb(0)
        for j in reversed(range(7)):
            c = arb(1)/factorial(2*j+k) if k < 2 else arb(2*j+2)/factorial(2*j+3)
            z = c + xx*z
        return z + square(arb(2)**-60)

    C, V, J0 = map(polynomial, range(3))
    assert V.abs_lower() > arb(98)/100 and C.abs_upper() < arb(106)/100
    assert C.abs_lower() > arb(94)/100
    # W=(cosh x-cosh(xv))*cosh(x)/(x^2*V^2), -1<=v<=1.
    # |W|<1, |sinh(6x)/(6x)|<4.
    return V/(2*C), J0/(4*C), square(1), square(1), square(1), square(4)


def bound(d, s, g=1):
    """Bound |F_c(d^4)-G(sd,g*d^4)| and test analyticity on a complex box."""
    h, J, *moments = small_cell(d, s)
    u, z = s*s, d*h
    A = 2*g + u*u*J
    B = u*(h*h+J) + 2*g*d*d*h*h
    assert A.real > 0 and not (1-u*z*z).contains(0)
    P = h/A.sqrt()
    L2 = B/A + 2*P
    assert L2.real > 0
    R = L2.sqrt()/2
    products = [
        P*(1+u*z**2)**2 + 4*R*z*(1+u*z**2) + 4*z**2,
        z**2*(1-u*P)**2 + 4*R*z*(1+P*u) + 4*P + 4*R**2*u*z**2,
        (1+u*P)*z + 2*R,
        P*((3-u*P)**2 + 12*R**2*u),
        P*(1+P*u)**2 + 4*R**2*(2+P*u)]
    assert all(x.real > 0 for x in products)

    def enclosure(*vals):
        mag = arb(1)
        for v in vals:
            mag /= v.abs_lower()
        return square(mag)

    a, b, c, e, f = products
    reciprocals = enclosure(a), enclosure(b, c, c), enclosure(e, f)
    val = combine(d, s, h, J, *moments, g, reciprocals)
    diff = dense(d) - val
    assert diff.is_finite()
    return diff.abs_upper()
