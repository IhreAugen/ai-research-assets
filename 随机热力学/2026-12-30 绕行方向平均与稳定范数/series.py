"""Independent rational checks of the two-line average and the chord.
No use of the beta antiderivatives in the construction of the reference intervals.
"""
from math import comb
from functools import lru_cache
from tables import Ball as A, Q, emit, pair, ctx
ctx.prec=2304  # initialize the enclosure of pi at the same precision
from envelope import moments

@lru_cache(None)
def tail_power(p,j,k):
    # E(1-u)^j (1-w)^k, u,w orthogonal coordinate squares.
    # Expand (1-w)^k, integrate over w given u, then integrate in u.
    if j<k:
        return tail_power(p,k,j)
    # Alternative finite polynomial in w alone.
    return sum((-1)**l*comb(k,l)*Q(1,comb(p+l-1,l))*Q(p+l-1,p+j+l-1)
               for l in range(k+1))

@lru_cache(None)
def polys(p,n):
    # B=p*t, r=B/(B+1). Cross moments of powers (1-u)^j (1-w)^k.
    # K=E p*u (1-r(1-w))^1/2 (1-r(1-u))^-1/2
    # M=E [F1/F2 + 1/(F1 F2) - 2/F2].
    inv=[Q(comb(2*j,j),4**j) for j in range(n+1)]
    root=[c/Q(1-2*j) for j,c in enumerate(inv)]
    K=[]
    M=[]
    for l in range(n+1):
        a=b=d=e=Q(0)
        for j in range(l+1):
            k=l-j
            u=tail_power(p,j,k)
            a+=p*inv[j]*root[k]*(u-tail_power(p,j+1,k))
            b+=root[j]*inv[k]*u
            d+=inv[j]*inv[k]*u
            e+=root[j]*inv[k]*tail_power(p,0,k)
        K.append(a)
        M.append(b+d-2*e-(prev if l else Q(0)))
        prev=d
    assert K[:2]==[1,Q(-1,2*(p+1))]
    assert M[:3]==[0,0,Q(1,2*p*(p+1))]
    return K,M

def alternate():
    out=[]
    n=160
    for p in (2,3,4,6,10,16,24):
        K,M=polys(p,n)
        for B in (Q(1,1024),Q(1,8),Q(1,2),Q(1),Q(2)):
            r=B/(1+B)
            # At degree l: l+1 products of two coefficients of magnitude <=1,
            # normalized nonnegative kernel moment <=1. M has four summands
            # (last counted twice) plus a shifted inverse product.
            tail=5*r**(n+1)*(n+2)/(1-r)**2
            k0=sum(w*r**j for j,w in enumerate(K))
            m0=sum(w*r**j for j,w in enumerate(M))
            a,b,_,_=moments(p,A(B))
            assert abs(a-k0)<tail and abs(b-m0)<tail and tail<Q(1,10**23)
            out.append({'genus':p,'B':str(B),'degree':n,'error_bound_exact':str(tail),
                **pair('K0_arb',a,21),**pair('M0_arb',b,21),
                **pair('K0_series',k0,21),**pair('M0_series',m0,21)})
    emit('crosschecks',out)
    print(len(out),'rational series crosschecks')

def mixed(p,j,k,l):
    # Coefficient of a^l obtained by expanding the Gaussian determinant in a.
    if l>min(j,k):
        return Q(0)
    ans=0
    for s in range(j-l+1):
        for t in range(k-l+1):
            coeff=comb(s+t,s)*(comb(p-3+s+t,s+t) if p>2 else int(s+t==0))
            ans+=coeff*comb(j-s,l)*comb(k-t,l)
    return Q(ans,comb(p+j+k-1,j+k)*comb(j+k,j))

def chord():
    rows=[]
    for p in (2,3,5,9,32):
        for j in range(1,11):
            for k in range(j,11):
                a=[mixed(p,j,k,l) for l in range(j+1)]
                assert all(c>0 for c in a)
                assert a[0]==tail_power(p,j,k)
                assert sum(a)==Q(p-1,p+j+k-1)
                # Independent direct expansion in the first two coordinates
                # at squared overlap 1/3. Angular averaging forces equal phases.
                r=Q(1,3)
                val=sum(a[l]*r**l for l in range(len(a)))
                ref=Q(0)
                for h in range(k+1):
                    for e in range(h+1):
                        b=h-e
                        # E u^e w^b(1-u)^j, w|u=(1-u)*Beta(1,p-2).
                        w=Q(1,comb(p+b-2,b))*Q(p-1,(p+j+h-1)*comb(p+j+h-2,e))
                        ref+=(-1)**h*comb(k,h)*comb(h,e)**2*r**e*(1-r)**b*w
                assert ref==val
                rows.append({'p':p,'j':j,'k':k,'orthogonal':str(a[0]),
                             'same':str(sum(a)),'one_third':str(val),
                             'strict_chord_gap':str((1-r)*a[0]+r*sum(a)-val)})
    emit('chord',rows)
    print(len(rows),'exact projections checked')
if __name__=='__main__':
    chord()
    alternate()
