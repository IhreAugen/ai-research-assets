"""Two signs of the spectral parameter and mixed signs in the static bound.
Compute Green entries and the full simple-path/cofactor expansion independently.
"""
from order import (Q,Mat,Ball,edges,diag,msum,sub,order,emit,record,hits,
                   pair,sym,D,trace,terminal)
from markers import sample
from witness import model
from itertools import combinations,product
from random import Random
from functools import lru_cache

def paths(F,i,j,allowed):
    if i==j:
        yield (i,),Q(1)
        return
    allowed=allowed-{i}
    for k in sorted(allowed):
        if F[i,k]:
            for tail,r in paths(F,k,j,allowed):
                yield (i,)+tail,r*F[i,k]

def check_clock(F,U,p,stats):
    G,P,T,V,R,S=order(F,U)
    n=F.nrows()
    hh=list(hits(G,P))
    B=diag(msum(F+U))-F
    allstates=frozenset(range(n))
    @lru_cache(None)
    def base(I):
        if not I:
            return Q(1),[Q(0)]*n
        J=sorted(I)
        A=sub(B,J,J)
        v=[Q(0)]*n
        inv=A.inv()
        for r,k in enumerate(J):
            v[k]=inv[r,r]
        return A.det(),v
    cache={}
    for i,j in edges(P):
        ps=[]
        for seq,r in paths(F,i,j,allstates):
            comp=allstates.difference(seq)
            val=r*base(comp)[0]/base(allstates)[0]
            ps.append((comp,val/G[i,j]))
        assert sum(x for m,x in ps)==1
        cache[i,j]=ps
        stats['cofactor_terms']+=len(ps)
        for k in range(n):
            prob=G[i,k]*G[k,j]/(G[i,j]*G[k,k])
            pred=sum(prob0*(1-base(comp)[1][k]/G[k,k]) for comp,prob0 in ps)
            assert prob==pred and 0<=pred<=1
            stats['cofactor_hits']+=1
    scale=1/max(msum(G*diag(p)))
    hit_cap=sum(x[2] for x in hh)
    for sign in (Q(-3,4),Q(-1,8),Q(1,2),Q(7)):
        t=sign*scale
        y=[t*x for x in p]
        A=B+diag(y)
        Z=A.inv()
        assert all(Z[i,j]>=0 for i,j in product(range(n),repeat=2))
        assert all(1+y[i]*G[i,i]>0 for i in range(n))
        z=[Ball(1+y[i]*G[i,i]).log() for i in range(n)]
        actual=cap=Ball(0)
        for i,j in edges(P):
            f=Ball(G[i,j]/Z[i,j]).log()
            rhs=sum(Ball(G[i,k]*G[k,j]/(G[i,j]*G[k,k]))*z[k] for k in range(n))
            alt=sum(r*sub(A,sorted(comp),sorted(comp)).det()/A.det()
                    for seq,r in paths(F,i,j,allstates)
                    for comp in [allstates.difference(seq)])
            assert alt==Z[i,j]
            assert (rhs-f).contains(0) or rhs>f
            actual+=Ball(P[j,i])*f
            cap+=Ball(P[j,i])*rhs
            stats['conditional_laplace']+=1
        assert (cap-sum(Ball(x[1])*w for x,w in zip(hh,z))).contains(0)
        assert cap-Ball(t)<hit_cap
        stats['positive' if sign>0 else 'negative']+=1
    return hit_cap

def hidden_components(F):
    left=set(range(F.nrows()))
    while left:
        C={min(left)}
        for _ in range(F.nrows()):
            C|={v for u,v in edges(F) if u in C}
        left-=C
        yield C

def trial(F,U,z,stats):
    """Mixed shifts y=Fh/h−F1. Compare static dual to both contact and
    net-boundary determinant bounds. Coupling uses common probability mass first.
    """
    n=F.nrows()
    d=msum(F)
    e=msum(F.transpose())
    b=msum(U)
    delta=[x-y for x,y in zip(d,e)]
    y=[sum(F[i,j]*(z[j]/z[i]-1) for j in range(n)) for i in range(n)]
    if min(y)<0<max(y):
        stats['mixed']+=1
    value=sum(Ball(delta[i])*Ball(z[i]).log()-Ball(y[i]) for i in range(n))
    for kind in ('all','net'):
        retained={i for i in range(n) if (b[i] if kind=='all' else delta[i])}
        for C in hidden_components(F):
            if not C.intersection(retained):
                retained.add(min(C))
        I=frozenset(range(n))-retained
        T=trace(F,[int(i in retained) for i in range(n)])
        M=diag(d)-F
        A=M+diag(y)
        @lru_cache(None)
        def det(B):
            J=sorted(B)
            D=sub(M,J,J).det()
            E=sub(A,J,J).det()
            assert D>0 and E>0
            return D,E
        def terms(i,j):
            out={}
            for seq,w in paths(F,i,j,I|{i,j}):
                comp=I.difference(seq)
                key=frozenset(seq[1:-1])
                out[key]=out.get(key,Q(0))+w*det(comp)[0]/det(I)[0]/T[i,j]
            assert sum(out.values())==1
            return out
        cost=sym(T)
        rough=sym(T)
        for i,j in edges(T):
            if i>=j:
                continue
            x,y0=terms(i,j),terms(j,i)
            f,g=T[i,j],T[j,i]
            assert set(x)==set(y0)
            L=max(len(u-v) for u in x for v in y0)
            dist=lambda t,u: Ball(len(t-u))*D(g,f)+Ball(len(u-t))*D(f,g)
            total=sum(abs(x[t]-y0[t]) for t in x)/2
            if total:
                cost+=sum(Ball((x[u]-y0[u])*(y0[v]-x[v])/total)*dist(u,v)
                          for u in x for v in y0 if x[u]>y0[u] and y0[v]>x[v])
            rough+=Ball(L)*(D(f,g)+D(g,f))
            stats['matched_pairs']+=1
        assert (rough-cost).contains(0) or rough>cost
        assert (cost-value).contains(0) or cost>value
        stats['mixed_or_flat_bounds']+=1

def main():
    stats=dict(positive=0,negative=0,conditional_laplace=0,
               cofactor_terms=0,cofactor_hits=0,mixed=0,matched_pairs=0,
               mixed_or_flat_bounds=0)
    rng=Random(517)
    rows=[]
    for n in range(3,8):
        for k in range(24):
            F,U,p=sample(n,k)
            cap=check_clock(F,U,p,stats)
            for _ in range(3):
                trial(F,U,[Q(rng.randint(1,53),rng.randint(1,19))
                           for j in range(n)],stats)
            rows.append(dict(n=n,case=k,**pair('increment',cap)))
    for L in (1,2,4):
        for e in (False,True):
            F,U,h,r=model(3,L,False,2,1,e)
            trial(F,U,h,stats)
            cap=check_clock(F,U,[Q(1,len(h))]*len(h),stats)
            rows.append(dict(n=len(h),case=24+int(e),**pair('increment',cap)))
    stats['networks']=len(rows)
    emit('laplace',rows)
    record('path_check',stats)
    print(stats)
if __name__=='__main__':
    main()
