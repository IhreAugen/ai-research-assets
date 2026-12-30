"""Continuous radial profile. Ordered moments by certified Taylor integration."""
import itertools,math
from collections import Counter,defaultdict
from flint import arb,arb_series,arb_poly,ctx
from common import Q,emit,fmt,ub,exact,radius

DEG=8
ORDER=72
DEPTH=8
def words(count,budget):
    if count==0:
        yield ()
    else:
        for k in range(budget+1):
            for p in words(count-1,budget-k):
                yield (k,)+p

def basis():
    tally=defaultdict(Counter)
    for n in range(DEG+1):
        # Entry of (U D^n U): x0 is a special vertex, x1...xn are symmetric
        # after the corresponding exponents have been sorted. Each edge carries
        # at least one power, located at the larger of its two endpoints.
        for perm in itertools.permutations(range(n+1)):
            idx=[max(perm[i],perm[i+1]) for i in range(n)]
            for w in words(2*n+1,DEG-n):
                a=w[0];b=w[1:n+1];e=tuple(1+d for d in w[n+1:])
                v=[0]*(n+1)
                for j in range(n+1):
                    v[perm[j]]+=w[j]
                for j in range(n):
                    v[idx[j]]+=e[j]
                assert sum(v)<=DEG
                key=(a,tuple(sorted(b)),tuple(sorted(e)))
                tally[key][tuple(v)]+=1
    needed={()}
    for t in tally.values():
        for w in t:
            for j in range(1,len(w)+1):
                needed.add(w[:j])
    return tally,sorted(needed,key=lambda w:(len(w),w))

def mesh():
    p=[Q(0)]
    for k in range(DEPTH):
        p.extend(1-Q(8-j,2**(k+3)) for j in range(1,5))
    assert p[-1]==1-Q(1,2**DEPTH)
    return [-x for x in p[:0:-1]]+p

def integrate(needed):
    # Ordered prefix integrals I_w(x). Derivative I_(w,j)'=I_w*x^j*bump(x).
    ctx.cap=ORDER+1
    z=arb(0)
    points=mesh()
    tail=Q(1)+points[0]
    loss=exact(tail)*(-1/(1-exact(points[0])**2)).exp()
    values={():arb(1)}
    for w in needed[1:]:
        values[w]=arb(0,(loss**len(w)/math.factorial(len(w))).upper())
    bound=arb(3).exp()*3/2/arb(3)**(ORDER+1)
    for left,right in zip(points,points[1:]):
        d=right-left
        assert d>0 and 4*d<=1-abs(left)
        h=exact(d)
        X=arb_series([exact(left),h])
        B=h*(-1/(1-X*X)).exp()
        rhs=[B]
        for _ in range(DEG):
            rhs.append(rhs[-1]*X)
        local={():arb_series([1])}
        for w in needed[1:]:
            L=(local[w[:-1]]*rhs[w[-1]]).integral()+values[w]
            assert L.prec>=ORDER+1
            local[w]=L
            values[w]=arb_poly(L.coeffs())(1)+radius(bound)
    # Right tail. Cases of one or more omitted final points have total
    # unnormalized mass at most exp(2)*loss by the simplex estimate.
    for w in needed[1:]:
        values[w]+=radius(arb(2).exp()*loss)
    A=values[(0,)]
    assert exact('0.443')<A<exact('0.445')
    vals={w:v/A**len(w) for w,v in values.items()}
    for w in needed:
        r=w[::-1]
        if r in vals:
            assert vals[w].overlaps((-1)**sum(w)*vals[r])
        if sum(w)==0:
            assert vals[w].contains(exact(Q(1,math.factorial(len(w)))))
    # A singleton inserted in a second word gives every interleaving.
    ntests=0
    for w in needed:
        for j in range(1+DEG-sum(w)):
            s=[w[:p]+(j,)+w[p:] for p in range(len(w)+1)]
            if s and all(t in vals for t in s):
                assert (vals[w]*vals[(j,)]).overlaps(sum(vals[t] for t in s))
                ntests+=1
    print("shuffles",ntests,flush=True)
    emit("ordered",["word","lo","hi"],[
        [pack(w)]+fmt(vals[w],34) for w in needed[1:]])
    emit("bump",["normalization_lo","normalization_hi","panels","degree",
                 "omitted_mass_bound","local_remainder_bound","word_radius_bound"],[
        fmt(A,26)+[len(points)-1,ORDER,ub(loss,68),ub(bound,52),
                    ub(max(x.rad() for x in vals.values()),46)]])
    return vals

def pack(w):
    return ''.join(map(str,w)) if w else '-'

def prepare():
    ctx.prec=224
    tally,needed=basis()
    print("basis",len(tally),len(needed),flush=True)
    vals=integrate(needed)
    data=[]
    for (a,b,e),count in sorted(tally.items()):
        v=sum(c*vals[w] for w,c in count.items())
        n=len(e)
        assert v.rad()<arb("1e-16")
        data.append([n,a,pack(b),pack(e),a+sum(b)+sum(e),sum(count.values())]+fmt(v,31))
    emit("paths",["n","left","rest","edges","total","multiplicity","lo","hi"],data)
if __name__=='__main__':
    prepare()
