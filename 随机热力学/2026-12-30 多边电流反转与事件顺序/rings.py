"""Reconstruct the single-source cycle decomposition. Test articulation splitting.
All rates are stationary fluxes. No numerical optimization is used.
"""
from random import Random
from order import (Q,Mat,diag,plus,msum,sub,edges,sym,Ball,terminal,D,emit,
                   pair,record,order)
from itertools import product

def load_boundary(F):
    delta=[x-y for x,y in zip(msum(F),msum(F.transpose()))]
    return [max(Q(0),x) for x in delta],[max(Q(0),-x) for x in delta]
def alt_ring(n,case):
    rng=Random(n*100+case)
    # Prescribe an ordered list of strictly positive sinks and arbitrary
    # two-way traffic. Randomly transpose for half of the cases.
    val=[Q(0) if (case%5==0 or rng.randrange(6)==0) else Q(rng.randint(1,18))
         for _ in range(n-1)]
    val[-1]=Q(rng.randint(1,8))
    z=Q(rng.randint(-140,80))
    F=Mat(n,n)
    for i in range(n):
        if i:
            z-=val[i-1]
        t=Q(rng.randint(1,64),rng.randint(1,6))
        plus(F,i,(i+1)%n,t+max(z,Q(0)),t+max(-z,Q(0)))
    return F if case%2==0 else F.transpose()
def directed(Y,F):
    return sum((D(Y[i,j],F[i,j]) for i,j in edges(F)),Ball(0))
def single(F,case):
    n=F.nrows()
    a,b=load_boundary(F)
    if len([i for i,x in enumerate(a) if x])>1 or a[0]==0:
        F=F.transpose()
        a,b=b,a
    assert a[0]==sum(a)>0
    G,P,R=terminal(F,a,b)
    phi=[a[0]*G[i,0] for i in range(n)]
    u=[1/t for t in phi]
    c=F*diag(phi)
    assert msum(c)==msum(c.transpose()) and min(u)==u[0]==1
    assert (sum(Ball(b[i])*Ball(u[i]).log() for i in range(n))-R).contains(0)
    raw=c[0,1]-c[1,0]
    if raw<0:
        I=[0]+list(range(n-1,0,-1))
        F=sub(F,I,I)
        c=sub(c,I,I)
        u=[u[i] for i in I]
        raw=-raw
    assert raw>0
    assert all(c[i,(i+1)%n]-c[(i+1)%n,i]==raw for i in range(n))
    m=max(u)
    r=u.index(m)
    assert 0<r<n and all(u[i]<u[i+1] for i in range(r))
    assert all(u[i]>=u[(i+1)%n] for i in range(r,n))
    core=Mat(n,n)
    Y=Mat(n,n)
    for i in range(n):
        j=(i+1)%n
        k=(m-u[j])/(u[j]-u[i]) if i<r else Q(0)
        assert raw*k<=c[j,i]
        core[i,j]=raw*(1+k)*u[j]
        core[j,i]=raw*k*u[i]
        if i<r:
            assert core[i,j]-core[j,i]==m*raw
            Y[i,j]=core[i,j]-raw*(m-1)
            Y[j,i]=core[j,i]
        else:
            Y[i,j]=raw*(m+1-u[j])
            assert Y[i,j]>0
    rest=F-core
    Z=Y+rest.transpose()
    assert all(t>=0 for row in rest.tolist() for t in row)
    assert msum(Z+F)==msum((Z+F).transpose())
    B=sum((D(u[(i+1)%n],u[i]) for i in range(r,n)),Ball(0))
    A=D(m,Q(1))
    low=D(Q(1),m)
    assert ((n-r)*B-low).contains(0) or (n-r)*B>low
    assert (R-sym(rest)-Ball(raw)*(A+B)).contains(0)
    assert Ball(raw)*(r*low+(n-r)*A)>directed(Y,core) or (
            Ball(raw)*(r*low+(n-r)*A)-directed(Y,core)).contains(0)
    assert (n-1)*R>directed(Z,F) or ((n-1)*R-directed(Z,F)).contains(0)
    return dict(n=n,case=case,rise=r,sinks=sum(bool(x) for x in b),
        multiplier=str(raw),M=str(m),**pair('R0',R),**pair('trial',directed(Z,F)))
def join():
    rows=[]
    rng=Random(571)
    for h,k in product(range(3,8),repeat=2):
        # Two rings, articulation 0. Nonzero markers provide an independent
        # realization of projected margins in each block.
        A=alt_ring(h,3)
        B=alt_ring(k,2)
        L=list(range(h))
        J=[0]+list(range(h,h+k-1))
        F=Mat(h+k-1,h+k-1)
        for group,P in [(L,A),(J,B)]:
            for i,j in edges(P):
                F[group[i],group[j]]=P[i,j]
        a,b=load_boundary(F)
        for i in range(len(a)):
            t=Q(rng.randint(1,13))
            a[i]+=t
            b[i]+=t
        G,P,R=terminal(F,a,b)
        vals=[]
        for group,B0 in [(L,A),(J,B)]:
            mapping={v:i for i,v in enumerate(group)}
            C0=Mat(len(group),len(group))
            for i,j in edges(P):
                C0[mapping.get(i,0),mapping.get(j,0)]+=P[i,j]
            G0=sub(G,group,group)
            left=[a[i] for i in group]
            right=[b[i] for i in group]
            for v in set(range(len(a)))-set(group):
                left[0]+=a[v]*G[v,0]/G[0,0]
                right[0]+=G[0,v]*b[v]/G[0,0]
            Z,T,r=terminal(B0,left,right)
            assert Z==G0
            assert all(C0[i,j]==T[i,j] for i,j in edges(T) if i+j)
            h0,l0=load_boundary(B0)
            assert terminal(B0,h0,l0)[2]<=r
            vals.append(r)
        assert (R-sum(vals)).contains(0)
        rows.append(dict(first=h,second=k,**pair('R',R),**pair('A',vals[0]),
                   **pair('B',vals[1])))
    emit('blocks',rows)
    return len(rows)

def main():
    rows=[single(alt_ring(n,i),i) for n in range(3,14) for i in range(22)]
    emit('rings',rows)
    stats=dict(rings=len(rows),junctions=join(),
               split_sinks=sum(r['sinks']>1 for r in rows),
               max_rise=max(r['rise'] for r in rows))
    record('ring_check',stats)
    print(stats)
if __name__=='__main__':
    main()
