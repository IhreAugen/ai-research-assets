"""Check all nontrivial unoriented cuts of the small comparison networks.
Verify flow, normalization and clipping exactly. Arb certifies log inequalities.
"""
from itertools import product,combinations
from order import (Q,Mat,Ball,D,diag,edges,msum,pair,sym,order,
                   emit,record)
from scalar import C,beta,loss
from markers import sample
from witness import model

def pos(z):
    return z>0 or z.contains(0)
def W(P):
    return sum((D(min(P[i,j],P[j,i]),max(P[i,j],P[j,i]))
           for i,j in combinations(range(P.nrows()),2) if P[i,j]),Ball(0))
def prod(G,z):
    return msum(G*diag(z))
def cert(G,M,a,x,counter):
    """Check all steps of the cumulative bound by clipping at actual atoms."""
    dist=sorted(set(x))
    for t in dist:
        u=[min(t,x[i]) for i in range(len(x))]
        low=[v if y<=t else Q(0) for y,v in zip(x,a)]
        assert all(y>=v for y,v in zip(prod(M,u),low))
        assert all(v<=t for v in prod(G,low))
        counter['thresholds']+=1

def check(F,U,stats):
    n=F.nrows()
    G,P,T,V,R,S=order(F,U)
    b=msum(U)
    a=msum(U.transpose())
    d=msum(F+U)
    M=diag(d)-F
    x=prod(G,a)
    y=prod(G.transpose(),b)
    G0=G.transpose()
    cert(G,M,a,x,stats)
    cert(G0,M.transpose(),b,y,stats)
    Z=diag(a)*G0*diag(b)
    E=sum(a)-sum(msum(Z))
    assert E>=0
    for w in (x,y):
        assert 2*E==sum((a[i]+b[i])*(w[i]-1)**2 for i in range(n))+sum(
                      F[i,j]*(w[i]-w[j])**2 for i,j in edges(F))
    charge=[(max(t-1,Q(0)))**2/4 for t in x]
    fee=[(max(t-1,Q(0)))**2/4 for t in y]
    assert sum(a[i]*charge[i]+b[i]*fee[i] for i in range(n))<=E
    assert (R-E-sum((D(P[i,j],Z[i,j]) for i,j in edges(P)),Ball(0))).contains(0)
    w=W(P)
    assert pos(sym(P)-2*w) and pos(2*S-R-sym(P))
    vertices=set(range(n))
    peak=Ball(0)
    chosen=0
    for idx in range(1,2**(n-1)):
        L={i for i in range(n) if idx>>i&1}
        K=vertices-L
        f=sum((F[i,j] for i in L for j in K),Q(0))
        g=sum((F[j,i] for i in L for j in K),Q(0))
        stats['cuts']+=1
        if f==g:
            stats['equal']+=1
            continue
        if g>f:
            L,K=K,L
            g,f=f,g
        assert g>0
        p=sum(P[i,j] for i in L for j in K)
        q=sum(P[j,i] for i in L for j in K)
        assert q>0 and p-q==f-g and q<=g
        assert pos(w-D(q,p)) and pos(D(q,p)-D(g,f))
        ratio=f/g
        t=Ball(ratio)
        entropy=Ball(f-g)*t.log()
        assert Ball(C)*(w+R)>entropy
        if entropy>peak:
            peak=entropy
            chosen=idx
        for i,j in product(L,K):
            assert G[j,i]<=sum(G[j,h]*F[h,k]*G[k,i] for k,h in product(L,K))
        stats['reverse_paths']+=1
        # A positive test parameter on every nonzero cut, deliberately
        # independent of the adaptive scalar choices from pieces.csv.
        eta=Ball(1-1/ratio)**2/4
        assert beta(t)>eta
        low=Ball(0)
        exponent=Ball(0)
        for i,j in product(L,K):
            if not P[i,j]:
                continue
            r=Q(1,4)*(1-1/ratio)**2-charge[i]-fee[j]
            if r>0:
                low+=Ball(P[i,j]*r)
                exponent+=Ball(Z[i,j])*Ball(r).expm1()
        A=loss(eta)[0]
        assert pos(low+E-Ball(p)*eta)
        assert pos(Ball(g)*A-exponent)
        assert pos(R-low+exponent)
        assert pos(R+w-D(g,f)-Ball(f)*eta+Ball(g)*A)
        stats['weighted_duals']+=1
    return dict(cut=chosen,**pair('largest_cut',peak),
            **pair('energy',E),**pair('W',w),**pair('R',R),
            **pair('cut_cap',Ball(C)*(w+R)))
def main():
    stats=dict(thresholds=0,cuts=0,equal=0,weighted_duals=0,reverse_paths=0)
    rows=[]
    for n in range(3,9):
        for k in range(24):
            F,U,_=sample(n,k)
            rows.append(dict(n=n,case=k,**check(F,U,stats)))
    for L in (1,2,4):
        for extra in (False,True):
            F,U,h,r=model(3,L,False,2,2,extra)
            rows.append(dict(n=len(h),case=24+int(extra),**check(F,U,stats)))
    stats['networks']=len(rows)
    emit('cuts',rows)
    record('cut_check',stats)
    print(stats)
if __name__=='__main__':
    main()
