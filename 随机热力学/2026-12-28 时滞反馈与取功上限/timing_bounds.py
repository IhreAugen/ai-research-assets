"""Outward dyadic interval branch-and-bound for the best fixed middle time.

No numerical optimization library is used. Endpoints are enclosed by conditional
variance estimates. Interior boxes use tangent bounds and a verified midpoint.
"""
import math
from fractions import Fraction as F
from pathlib import Path
import json
from functools import lru_cache

BITS = 132
Q = 1 << BITS


def ceildiv(x, y):
    return -((-x)//y)


class I:
    def __init__(self, x, y=None):
        if y is None:
            z = F(x)
            self.lo = z.numerator*Q//z.denominator
            self.hi = ceildiv(z.numerator*Q, z.denominator)
        else:
            assert x<=y
            self.lo, self.hi = x, y

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        if not isinstance(y, I):
            y = I(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        if not isinstance(y, I):
            y = I(y)
        p = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(p)//Q, ceildiv(max(p), Q))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, I):
            y = I(y)
        if y.lo<=0<=y.hi:
            raise ZeroDivisionError
        return self*I(Q*Q//y.hi, ceildiv(Q*Q, y.lo))

    def __rtruediv__(self, y):
        return I(y)/self

    def sq(self):
        low = 0 if self.lo<=0<=self.hi else min(self.lo**2, self.hi**2)
        return I(low//Q, ceildiv(max(self.lo**2, self.hi**2), Q))

    def absm(self):
        return max(abs(self.lo), abs(self.hi))

    def enclose(self, places=12):
        scale = 10**places
        return [self.lo*scale//Q, ceildiv(self.hi*scale, Q)]

    def pow(self, n):
        assert n>=0
        v, b = I(1), self
        while n:
            if n%2:
                v = v*b
            n //= 2
            if n:
                b = b.sq()
        return v


def root(x, n):
    """Nth root enclosure of a positive dyadic interval by integer powers."""
    assert x.lo>0
    if n == 2:
        return I(math.isqrt(x.lo*Q), math.isqrt(x.hi*Q)+1)
    lo, hi = 0, max(Q, x.hi)
    scale = Q**(n-1)
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**n<=x.lo*scale:
            lo = mid
        else:
            hi = mid
    left = lo
    lo, hi = 0, max(Q, x.hi)
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**n<=x.hi*scale:
            lo = mid
        else:
            hi = mid
    return I(left, hi)


@lru_cache(maxsize=14000)
def decay(t):
    """exp(-t) for nonnegative dyadic t<=2. Alternating series after scaling."""
    assert 0<=t<=2*Q
    x = -I(t,t)/16
    acc = I(1)
    for j in range(26, 0, -1):
        acc = 1+x*acc/j
    # Taylor degree 26 is an upper bound. The next term is smaller than 2^-132.
    assert math.factorial(27)*8**27>Q
    return I(acc.lo-1, acc.hi).pow(16)


P = I(F(4, 5))
W = 1-P
L = I(1)
N = 100
R = decay(2*Q)
R2 = R.pow(N)
Z = root((1-R)/(1-R2), N-1)
S = root(I(F(1,N)), N-1)
CHI = P*S+W*S.pow(N)
U = 1-CHI.sq()
A = P*Z
B = W*Z.pow(N)
A1 = A*(S-CHI)
B1 = B*(S.pow(N)-CHI)
V = 2*(1-(P*R+W*R2))
J = A*(1-R)+B*(1-R2)
BASE = J.sq()/(2*V)
MU = P+N*W
# At the blind delay the endpoint covariance of the old innovation is zero.
assert (A1*(1-R)+B1*(1-R2)).lo<=0<=(A1*(1-R)+B1*(1-R2)).hi


def box(left, right, use_old, vectors=False):
    """Regression on the whole contrast followed by its orthogonal complement."""
    a = I(decay(right).lo, decay(left).hi)
    b = I(decay(2*Q-left).lo, decay(2*Q-right).hi)
    af, bf = a.pow(N), b.pow(N)
    X, Y = 1-(P*a+W*af), 1-(P*b+W*bf)
    Xp, Yp = P*a+N*W*af, -P*b-N*W*bf
    c, cp = X+V/2-Y, Xp-Yp
    d, dp = 2*X-c.sq()/V, 2*Xp-2*c*cp/V
    if d.lo<=0:
        return None
    f = A*(1-a)+B*(1-af)-c*J/V
    g = A1*(1-a)+B1*(1-af)
    fp = A*a+N*B*af-cp*J/V
    gp = A1*a+N*B1*af
    if vectors:
        xpp, ypp = -P*a-N*N*W*af, -P*b-N*N*W*bf
        cpp = xpp-ypp
        dpp = 2*xpp-2*(cp.sq()+c*cpp)/V
        fpp = -A*a-N*N*B*af-cpp*J/V
        gpp = -A1*a-N*N*B1*af
        def entry(v, vp, vpp, norm):
            base = root(2*d*norm,2)
            a1 = dp/d
            second = (vpp-vp*a1+v*(3*a1.sq()/4-dpp/(2*d)))/base
            return v/base, second
        return entry(f,fp,fpp,L), entry(g,gp,gpp,U)
    z = f.sq()
    zp = 2*f*fp
    if use_old:
        z = z+g.sq()/U
        zp = zp+2*g*gp/U
    val = BASE+z/(2*d)
    der = (zp*d-z*dp)/(2*d.sq())
    return val, der


def endpoint(width):
    # For q=min(t,T-t), c here refers to the shorter contrast at either end.
    # Its variance is >=2 mu q exp(-N q), covariance with total <=2 mu q.
    # The two unconditioned measurement covariances have magnitude <= mu q.
    e = I(width,width)
    lower = 2*MU*decay(N*width)-4*MU.sq()*e/V
    assert lower.lo>0
    numerator = (MU*(1+2*J/V)).sq()+(2*MU).sq()/U
    return BASE+e*numerator/(2*lower)


def certify(use_old, digits=10):
    edge = Q >> 17
    cap = endpoint(edge).hi
    best_t = Q//32 if use_old else Q
    best, _ = box(best_t,best_t,use_old)
    tol = Q//10**digits
    n, discarded, maxdepth = 0, 0, 0
    queue = [(edge, 2*Q-edge,0)]
    retained = []
    while queue:
        l, r, depth = queue.pop()
        maxdepth = max(maxdepth, depth)
        assert depth<80
        m = (l+r)//2
        n += 1
        est = box(l,r,use_old)
        center, _ = box(m,m,use_old)
        if center.lo>best.lo:
            best, best_t = center, m
        if est:
            interval, deriv = est
            upper = min(interval.hi, center.hi+ceildiv(deriv.absm()*max(r-m,m-l),Q))
            if upper < best.lo or deriv.lo>0 or deriv.hi<0:
                # A global interior maximum has zero derivative. The excluded
                # boundary layers have their own uniform value bound.
                discarded += 1
                continue
            if upper-best.lo <= tol and r-l < Q//10**6:
                retained.append((l,r,upper))
                continue
        queue.extend([(l,m,depth+1),(m,r,depth+1)])
    assert cap<best.lo
    possible = [b for b in retained if b[2] >= best.lo]
    assert possible
    xlo, xhi = min(b[0] for b in possible),max(b[1] for b in possible)
    ylo, yhi = best.lo,max(b[2] for b in possible)
    assert ylo<=yhi and yhi-ylo<=tol and xhi-xlo<Q//100000
    return dict(record="both" if use_old else "recent", bits=BITS, boxes=n, derivative_or_value_pruned=discarded,
                retained=len(retained), possible=len(possible), deepest=maxdepth,
                time=I(xlo,xhi).enclose(), value=I(ylo,yhi).enclose(),
                witness=I(best_t,best_t).enclose(), endpoint_ceiling=I(cap,cap).enclose())


def continuous():
    """Exact two-rate boundary-value solve using dyadic enclosures."""
    beta = root((P*N*N+W*N)/(P+W*N), 2)
    assert 19*Q < beta.lo < beta.hi < 20*Q
    # exp(-2 beta) = exp(-beta/16)^32.
    tiny = I(decay(ceildiv(beta.hi,16)).lo,decay(beta.lo//16).hi).pow(32)
    rates, ends = (1,N), (R,R2)
    beta0 = [I(0),beta,-beta]
    f0, fT = [I(1),I(1),tiny], [I(1),tiny,I(1)]
    matrix = []
    for l in rates:
        matrix.append([I(1),I(0)]+[-e/(l-z) for z,e in zip(beta0,f0)])
    for l in rates:
        matrix.append([I(0),I(1)]+[-e/(l+z) for z,e in zip(beta0,fT)])
    matrix.append([I(1),I(1),I(2),(1-tiny)/beta,(1-tiny)/beta])
    def linear(A,y):
        B = [row+[rhs] for row,rhs in zip(A,y)]
        for j in range(len(A)):
            i = max(range(j,len(B)),key=lambda k:B[k][j].absm())
            B[i], B[j] = B[j], B[i]
            scale=B[j][j]
            B[j]=[x/scale for x in B[j]]
            for i in range(len(A)):
                if i==j:
                    continue
                factor=B[i][j]
                B[i]=[x-factor*y for x,y in zip(B[i],B[j])]
        return [row[-1] for row in B]
    def energy(p,q,norm):
        coeff=linear(matrix,[p/P,q/W,I(0),I(0),I(0)])
        out=(p+q)*coeff[0]+(p*R+q*R2)*coeff[1]
        for l,end,x in zip(rates,ends,[p,q]):
            for z,e0,eT,g in zip(beta0,f0,fT,coeff[2:]):
                out=out+x*g*(e0-end*eT)/(l+z)
        return out/(2*norm)
    recent=energy(A,B,I(1))
    gain=energy(A1,B1,U)
    assert recent.hi<I(F(270987,10**6)).lo
    return dict(beta=beta.enclose(),recent=recent.enclose(), gain=gain.enclose(),
                both=(recent+gain).enclose())


def machin():
    # 333/106 < pi < 355/113 (verified by Machin's formula below).
    def atan_inv(k):
        v = sum((F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(26)),F(0))
        return I(I(v).lo,I(v+F(1,53*k**53)).hi)
    pi=16*atan_inv(5)-4*atan_inv(239)
    assert pi.lo>I(F(333,106)).hi and pi.hi<I(F(355,113)).lo
    return pi


def selector():
    """At 7/200 or 21/20, choose by comparing two standardized magnitudes."""
    def diagonal(t):
        lo, hi=I(t).lo, I(t).hi
        recent = box(lo,hi,False)[0]
        full = box(lo,hi,True)[0]
        return recent, full-recent
    e0,e1=diagonal(F(7,200))
    l0,l1=diagonal(F(21,20))
    pi=machin()
    result=(e0+e1+l0+l1)/2+(e1-e0+l0-l1)/pi
    assert result.lo>I(F(27167,100000)).hi
    return dict(early="7/200",late="21/20",first_early=e0.enclose(),innovation_early=e1.enclose(),
                first_late=l0.enclose(),innovation_late=l1.enclose(),achieved=result.enclose())


def run():
    out = dict(scale=10**12, time_interval=[0,2], boundary_width="1/131072",
               single_hold=BASE.enclose(), exp_minus_lag=S.enclose(), exp_minus_delay=Z.enclose(),
               results=[certify(False), certify(True)],adaptive=selector(),continuous=continuous())
    assert out["adaptive"]["achieved"][0]>out["results"][1]["value"][1]
    assert out["adaptive"]["achieved"][0]>out["continuous"]["recent"][1]
    Path(__file__).with_name("timing.json").write_text(json.dumps(out, indent=2)+"\n",
                                                      encoding="utf-8", newline="\n")
    print(out, flush=True)
    return out


if __name__=="__main__":
    run()
