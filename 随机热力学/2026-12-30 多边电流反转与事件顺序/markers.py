"""Exact binary-marker identity, contact inverse, hit bounds and limiting trace.
All the calculations here use rational rates, rational probabilities and Arb.
"""
from order import (Q,Mat,Ball,diag,edges,msum,sym,verify_support,D,hits,
                   marker,terminal,order,emit,record,plus,grid,pair,fmt)
from itertools import combinations,product
from random import Random
from math import comb
from witness import model

def sample(n,case):
    """A connected bidirectional network with at least two observed edges.
    Solve for the stationary measure in rationals, then rescale to visible rate 1.
    """
    rng=Random(12491+n*1000+case)
    paths=[(i,i+1) for i in range(n-1)]+[(0,n-1)]
    pairs=[e for e in combinations(range(n),2) if e not in paths]
    rng.shuffle(pairs)
    links=paths+pairs[:rng.randrange(len(pairs)+1)]
    rng.shuffle(links)
    m=rng.randrange(2,len(links)+1)
    F,U=Mat(n,n),Mat(n,n)
    for z,(i,j) in enumerate(links):
        plus(U if z<m else F,i,j,rng.randrange(1,24),rng.randrange(1,24))
    A=F+U
    W=diag(msum(A))-A.transpose()
    for j in range(n):
        W[n-1,j]=1
    pi=W.solve(Mat([[0]]*(n-1)+[[1]]))
    p=[pi[i,0] for i in range(n)]
    w=sum(msum(diag(p)*U))
    B=diag([x/w for x in p])
    return B*F,B*U,p

def insertion(F,a,b,k,t,G,P,R,stats):
    H=1/G[k,k]
    c=t/(H+t)
    ra=list(a)
    rb=list(b)
    ra[k]+=t
    rb[k]+=t
    G2,P2,R2=terminal(F,ra,rb)
    T=Mat(len(b),len(b))
    for i,j in product(range(len(b)),repeat=2):
        T[i,j]=G[i,j]-c*G[i,k]*G[k,j]/G[k,k]
    assert G2==T
    delta=Ball(0)
    slope=Ball(0)
    visit=Q(0)
    for i,j in edges(P):
        p=G[i,k]*G[k,j]/(G[k,k]*G[i,j])
        q=G[j,k]*G[k,i]/(G[k,k]*G[j,i])
        assert (p==0)==(q==0) and (p==1)==(q==1)
        visit+=P[j,i]*p
        if p:
            delta+=Ball(P[i,j])*(D(c*p,c*q)+D(1-c*p,1-c*q))
            slope+=Ball(P[i,j]/H)*D(p,q)
    deriv,rho=marker(G,a,b,k)
    assert visit==rho*H
    assert (delta-(R2-R)).contains(0) and (slope-deriv).contains(0)
    assert (delta==0 and slope==0) or (delta>0 and slope>0)
    if delta>0:
        assert delta<Ball(t)*slope
    stats['marker_trials']+=1
    stats['strict_gains']+=int(delta>0)
    return delta,slope
def reversible(T):
    scale={}
    remaining=set(range(T.nrows()))
    while remaining:
        i=remaining.pop()
        scale[i]=Q(1)
        stack=[i]
        while stack:
            j=stack.pop()
            for k in range(T.ncols()):
                if T[j,k]:
                    v=scale[j]*T[j,k]/T[k,j]
                    if k in remaining:
                        remaining.remove(k)
                        stack.append(k)
                        scale[k]=v
                    elif scale[k]!=v:
                        return False
    return True

def contact_check(F,U,stats):
    n=F.nrows()
    a=msum(U.transpose())
    b=msum(U)
    G,P,T,V,R,S=order(F,U)
    db=reversible(T)
    if db:
        assert (sym(T)-R).contains(0)
    else:
        assert sym(T)>R
    stats['integrable']+=int(db)
    stats['cyclic_trace']+=int(not db)
    # Infer actual event frequencies, then reconstruct from an absorbing
    # embedded-chain calculation independent of the stationary Green inverse.
    E=edges(U)
    total=msum(F+U)
    W=diag([1/x for x in total])
    f=Mat(n,len(E))
    for t,(i,j) in enumerate(E):
        f[i,t]=U[i,j]
    Z=(diag([1]*n)-W*F).solve(W*f)
    assert all(x==1 for x in msum(Z))
    for i,j in E:
        for t,(k,l) in enumerate(E):
            assert Z[j,t]/U[k,l]==G[j,k]
    qs=list(hits(G,P))
    gains=0
    for k in range(n):
        prev=Ball(0)
        old=None
        for factor in (Q(1,3),Q(1),Q(7)):
            val,slope=insertion(F,a,b,k,qs[k][0]*factor,G,P,R,stats)
            assert (val==0 and prev==0) or val>prev
            if old is not None and val>0:
                assert val/Ball(factor)<old
            prev=val
            old=val/Ball(factor)
        gains+=int(b[k]>0 and prev>0)
    assert (gains==0)==db
    return dict(n=n,m=len(E)//2,s=sum(x>0 for x in b),db=int(db),
                **pair('V',V),**pair('R',R),**pair('S',S),
                **pair('trace',V+sym(T)),**pair('hit_upper',S+sum(x[2] for x in qs)))

def sweep():
    F,U,_,_=model(3,2,False,2,1)
    a=msum(U.transpose())
    b=msum(U)
    G,P,T,V,R,S=order(F,U)
    records=[]
    for k in (0,3):
        H=1/G[k,k]
        for z in range(-48,49):
            ratio=Q(10)**(z//8)*Q(8+z%8,8)
            t=H*ratio
            gain,der=insertion(F,a,b,k,t,G,P,R,{'marker_trials':0,'strict_gains':0})
            records.append(dict(k=k,t_over_h=str(ratio),**pair('gain',gain),
                **pair('h_slope',Ball(H)*der),**pair('rate',S+gain)))
    emit('probes',records)
def main():
    stats=dict(marker_trials=0,strict_gains=0,integrable=0,cyclic_trace=0)
    rows=[]
    for n in range(3,9):
        for case in range(24):
            F,U,p=sample(n,case)
            rows.append(dict(case=case,**contact_check(F,U,stats)))
    for i in (0,1):
        F,U,_,_=model(3,2,False,2,1,bool(i))
        rows.append(dict(case=24+i,**contact_check(F,U,stats)))
    emit('contacts',rows)
    sweep()
    stats.update(networks=len(rows),additional_probe_trials=194)
    record('contacts_check',stats)
    print(stats)
if __name__=='__main__':
    main()
