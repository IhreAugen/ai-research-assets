"""Exact local convexity and isolation of the optimal profiles for n = 4, 5.

Inputs are homogeneous integer polynomials P and D with cost 2n P/D on
the resistance simplex. The exterior of a small box is checked by simplex.py.
"""
from fractions import Fraction as Q
from math import isqrt, prod
import sympy as sp

# Trial resistance numerators at a common denominator. These are input data.
# Reversal invariance is imposed only on the trial point.
SEED = {4: (266497996892,162328858569,142346289078,162328858569,266497996892),
        5: (236310658537,143286524759,120402816704,120402816704,143286524759,236310658537)}
GRID = 10**26
RAD = GRID//10**4
PLACES = 10**24


def terms(T):
    return {k:int(v) for k,v in T.terms()}


def partial(z, i):
    """Directional derivative in e_i - e_n. z maps exponent tuples to integers."""
    out = {}
    for k,a in z.items():
        for j,s in ((i,1),(len(k)-1,-1)):
            if k[j]:
                key = k[:j]+(k[j]-1,)+k[j+1:]
                out[key] = out.get(key,0)+s*k[j]*a
    return {k:c for k,c in out.items() if c}


def powers(r,d):
    return [[x**i for i in range(d+1)] for x in r]


def value(z,p):
    return sum(a*prod(c[i] for c,i in zip(p,k)) for k,a in z.items())


def refine(n,P,D):
    # Two rational Newton steps for the tangential gradient of P/D.
    # At a point r let c=P(r)/D(r). We solve Hess(P-cD) h=-grad(P-cD).
    r = [v*(GRID//10**12) for v in SEED[n]]
    degree = int(P.total_degree())
    for _ in range(2):
        assert sum(r) == GRID and min(r)>0 and r == r[::-1]
        p = powers(r,degree)
        C = Q(value(terms(P),p),value(terms(D),p))
        Z = terms(P*C.denominator-D*C.numerator)
        rows = [partial(Z,i) for i in range(n)]
        g = sp.Matrix([value(d,p) for d in rows])
        H = sp.Matrix([[value(partial(d,i),p) for i in range(n)] for d in rows])
        st = -H.inv()*g
        q = [int(round(Q(v))) for v in st]
        q.append(-sum(q))
        r = [a+b for a,b in zip(r,q)]
        for i in range((n+1)//2):
            r[n-i] = r[i]
        if n%2 == 0:
            r[n//2] += GRID-sum(r)
        else:
            assert (GRID-sum(r))%2 == 0
            t = (GRID-sum(r))//2
            r[n//2] += t
            r[n//2+1] += t
    assert r == r[::-1] and sum(r) == GRID and min(r) > RAD
    return r


def isolate(n,P,D):
    # From this point D is homogenized to the degree of P.
    D = D*sum(P.gens)**3
    deg = int(P.total_degree())
    x = refine(n,P,D)
    p = powers(x,deg)
    trial = Q(2*n*value(terms(P),p),value(terms(D),p))
    lo = Q(trial*PLACES//1-1,PLACES)
    hi = Q(trial*PLACES//1+1,PLACES)
    assert lo < trial < hi
    curv = {4:Q(1,10), 5:Q(7,10000)}[n]
    s = PLACES*GRID**(deg-2)
    l = powers([v-RAD for v in x],deg)
    h = powers([v+RAD for v in x],deg)
    grads = []
    for beta in (lo,hi):
        assert (beta*PLACES).denominator == 1
        Z = terms(P*(2*n*PLACES)-D*int(beta*PLACES))
        rows = [partial(Z,i) for i in range(n)]
        g2 = Q(sum(value(v,p)**2 for v in rows),(s*GRID)**2)
        grads.append(g2)
        if beta == lo:
            assert Q(value(Z,p),s*GRID**2) > g2/(2*curv)
        lower, upper = sp.zeros(n), sp.zeros(n)
        for i in range(n):
            for j in range(i+1):
                deriv = partial(rows[i],j)
                assert deriv == partial(rows[j],i)
                pos = {k:v for k,v in deriv.items() if v>0}
                neg = {k:v for k,v in deriv.items() if v<0}
                lower[i,j] = lower[j,i] = value(pos,l)+value(neg,h)
                upper[i,j] = upper[j,i] = value(pos,h)+value(neg,l)
        # Twice the midpoint, minus twice the bound on spectral error.
        spread = max((upper-lower)*sp.ones(n,1))
        M = upper+lower-(spread+2*curv*s)*sp.eye(n)
        assert all(M[:k,:k].det() > 0 for k in range(1,n+1))
    # Free coordinate errors in Euclidean norm are <= |grad|/curv.
    # Include the dependent coordinate via sqrt(n).
    err = n*max(grads)/(curv*curv)
    bound = isqrt(err.numerator*GRID**2//err.denominator)+1
    assert Q(bound,GRID) < Q(1,10**20)
    return dict(center=x,denominator=GRID,box_radius=RAD,curvature=str(curv),
                lower=str(lo),upper=str(hi),profile_error=bound,trial=str(trial))
