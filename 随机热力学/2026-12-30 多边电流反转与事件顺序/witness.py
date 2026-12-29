"""Rational lower witnesses. Use a single field with exp(beta) rational.
The tilted generator is never diagonalized, rounded or passed to a solver.
"""
from order import (Q,Mat,ctx,Ball,D,plus,edges,order,msum,sym,pair,
                   diag,hits,emit,record,terminal,fmt)
from itertools import combinations
from math import comb
import sys
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(100000)
def model(s,L,subdivide,m,power,extra=False):
    """s principal contacts 0,...,s-1, L slow sites. The fast route
    has an additional site iff subdivide. For extra=True include all possible
    visible pairs outside the principal contacts.
    """
    assert s>=3 and L>=1 and (s+1)//2<=m<=comb(s,2)-1+subdivide
    n=s+L+int(subdivide)
    F,U=Mat(n,n),Mat(n,n)
    r=Q(10**power)
    eps=1/r**(L+3)
    J=r-1
    u,v=0,s-1
    slow=[u]+list(range(s,s+L))+[v]
    fast=[v,n-1,u] if subdivide else [v,u]
    h=[Q(1)]*n
    for i,k in enumerate(slow):
        h[k]=r**i
    for i,j in zip(slow,slow[1:]):
        plus(F,i,j,1+eps,eps)
    for i,j in zip(fast,fast[1:]):
        plus(F,i,j,r+eps,eps)
    bridges=set(range(1,2*max(0,s-1-m),2))
    assert not bridges or max(bridges)<=s-3
    for i in range(s-1):
        plus(F if i in bridges else U,i,i+1,2*J,J)
    choices=[(i,j) for i,j in combinations(range(s),2)
             if not F[i,j] and not U[i,j]]
    for i,j in choices[:max(0,m-s+1)]:
        # Tiny current on every added chord, closed along the principal path.
        plus(U,i,j,2*eps,eps)
        for t in range(i,j):
            U[t+1,t]+=eps
    if extra:
        for i,j in combinations(range(n),2):
            if not F[i,j] and not U[i,j]:
                plus(U,i,j,eps,eps)
    assert len(edges(U))//2==(comb(n,2)-L-1-len(fast)+1 if extra else m)
    assert extra or all(U[i,j]!=U[j,i] for i,j in edges(U))
    return F,U,h,r
def rowtest(F,U,h):
    """Tilt beta_ij = log(U_ij h_j / (U_ji h_i)). Uniform holding masses."""
    n=F.nrows()
    expb=Mat(n,n)
    score=Ball(0)
    for i,j in edges(U):
        expb[i,j]=U[i,j]*h[j]/(U[j,i]*h[i])
        score+=Ball(U[i,j])*Ball(expb[i,j]).log()
    B=F+U
    for i,j in edges(U):
        B[i,j]/=expb[i,j]
        assert B[i,j]*h[j]==U[j,i]*h[i] and expb[i,j]*expb[j,i]==1
    z=(B-diag(msum(F+U)))*Mat([[t] for t in h])
    residual=[z[i,0]/h[i] for i in range(n)]
    return score,residual
def one(s,L,sub,m,power,extra,save=False):
    ctx.prec=max(320,144+4*power)
    F,U,h,r=model(s,L,sub,m,power,extra)
    n=len(h)
    J=r-1
    G,P,T,V,R,S=order(F,U)
    assert S>0
    score,res=rowtest(F,U,h)
    assert (score-V-Ball(J*(L+1))*Ball(r).log()).contains(0)
    assert all(x<=r for x in res)
    assert 0<max(res)<=J+Q(1,r)
    assert (R-sym(T)).contains(0) if not extra else R<sym(T)
    v=s-1
    if not extra:
        assert T[v,0]-T[0,v]==J
        bridges=set(range(1,2*max(0,s-1-m),2))
        assert all({i,j}=={0,v} or (abs(i-j)==1 and min(i,j) in bridges) for i,j in edges(T))
        assert all(T[i,i+1]==2*J and T[i+1,i]==J for i in bridges)
        assert (R-Ball(J)*(Ball(T[v,0]/T[0,v]).log()+len(bridges)*Ball(2).log())).contains(0)
    uniform=(score-n*Ball(max(res)))/S
    # Holding probabilities proportional to [res]+ plus 1/n uniform dust.
    weights=[max(Q(0),t)+Q(1,n) for t in res]
    best=max(x/w for x,w in zip(res,weights))*sum(weights)
    bound=(score-Ball(best))/S
    hitcap=1+sum((z for _,_,z in hits(G,P)),Ball(0))/S
    assert hitcap>=uniform and hitcap>=bound
    result=dict(n=n,s=sum(bool(x) for x in msum(U)),m=len(edges(U))//2,L=L,
        fast=1+int(sub),power=power,extra=int(extra),**pair('visible_per_J',V/Ball(J)),
        **pair('order_per_J',S/Ball(J)),**pair('flat',uniform),**pair('weighted',bound),
        **pair('hit_cap',hitcap))
    if not extra:
        A=T[0,v]
        C=T[v,0]
        cap=1+L*D(C,A)/S
        result.update(pair('trace_cap',cap))
        assert uniform<1+L and bound<cap and cap<1+L
    else:
        result.update(trace_cap_lo='',trace_cap_hi='')
    if save:
        data=dict(family=[s,L,int(sub),m,power,int(extra)],n=n,
               visible=[[i,j,str(U[i,j])] for i,j in edges(U)],
               hidden=[[i,j,str(F[i,j])] for i,j in edges(F)],
               h=list(map(str,h)),residual=list(map(str,res)),
               test_pi=[str(x/sum(weights)) for x in weights],bounds=result)
        return data
    return result

def main():
    rows=[]
    examples=[]
    for L in (1,2,4,6):
        for power in (1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512):
            rows.append(one(3,L,False,2,power,False))
    for s in range(3,8):
        for fast in (False,True):
            for m in range(s-1,comb(s,2)+int(fast)):
                for L in (1,3):
                    rows.append(one(s,L,fast,m,30,False))
    for s in range(4,11):
        for m in range((s+1)//2,s-1):
            for L in (1,3):
                rows.append(one(s,L,False,m,30,False))
    # Extra probes, now all sites are observed and the trace may dissipate.
    for L in (1,2,4):
        for power in (2,4,8,16,32,64,128):
            rows.append(one(3,L,False,2,power,True))
    for par in [(3,2,0,2,6,0),(4,2,1,6,8,0),(3,2,0,2,6,1)]:
        examples.append(one(*par,save=True))
    assert len(set(tuple(r.items()) for r in rows))==len(rows)
    emit('witness',rows)
    record('examples',examples)
    print('witness',len(rows),'networks and',len(examples),'explicit matrices')
    for r in rows:
        if (r['power']==512 or (r['extra'] and r['power']==128)):
            print(r['n'],r['extra'],r['flat_lo'],r['weighted_lo'],r['hit_cap_hi'])
if __name__=='__main__':
    main()
