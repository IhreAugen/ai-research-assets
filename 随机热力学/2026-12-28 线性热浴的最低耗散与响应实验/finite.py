"""A Gram test at several positive Laplace rates, including dependent columns.

The synthetic examples below are reproducibility checks. The proofs give the
exact kernel criterion and attainment argument without numerical rank choices.
"""
import numpy as np
from model import sym, skew, block, entropy, transfer, low, cut, one
from exact import csvwrite


def greduce(G,B,nodes):
    H=np.hstack([np.linalg.solve(B+x*np.eye(len(B)),G) for x in nodes])
    m=G.shape[1]
    Z=G.T@H
    M=H.T@H
    N=Z.T@np.tile(np.eye(m),(1,len(nodes)))-M*np.repeat(nodes,m)
    T=sym(N)-Z.T@Z
    V=Z.T@Z-skew(N)
    assert np.linalg.norm(N-H.T@B@H)<1e-11
    d,Q=np.linalg.eigh(M)
    keep=d>1e-12*d[-1]
    S=Q[:,keep]
    assert np.linalg.norm(Z@Q[:,~keep])<1e-8
    assert np.linalg.norm(T@Q[:,~keep])<1e-8
    assert low(S.T@T@S)>0
    Xinv=S/np.sqrt(d[keep])
    g=(Z@Xinv).T
    b=Xinv.T@N@Xinv
    P=Xinv@Xinv.T
    W=S@np.linalg.solve(S.T@T@S,S.T)
    val=np.trace((P+W)@Z.T@Z+P@V.T@W@V)
    err=max(np.linalg.norm(transfer(g,b,s)-transfer(G,B,s)) for s in nodes)
    assert abs(val-entropy(block(g,b)))<1e-7
    g0,b0=cut(G,B,nodes)
    assert abs(val-entropy(block(g0,b0)))<1e-7
    assert val<=entropy(block(G,B))+1e-7 and err<1e-9
    if len(nodes)==1 and keep.all():
        assert abs(val-one(Z,nodes[0],M))<1e-8
    return dict(rank=len(g),columns=len(M),gram_cost=val,
                full_cost=entropy(block(G,B)),max_error=err)


def test():
    rows=[]
    for n in (2,3,4,5,7):
        V=np.arange(1,n+1,dtype=float)
        G=.24*np.column_stack([np.cos(V),np.sin(V)])
        B=np.diag(np.geomspace(.4,4.,n))+skew(np.sin(V[:,None]*V[None,:]**2))
        for rates in ((.4,),(.4,3.),(.1,.8,9.)):
            rows.append(dict(n=n,k=len(rates),**greduce(G,B,rates)))
    csvwrite("gram",rows)
    assert any(x["rank"]<x["columns"] for x in rows)
    assert any(x["gram_cost"]<x["full_cost"]-1e-4 for x in rows)
    # Send two rates away while keeping both their skew couplings and the
    # calibrated forcing nonzero. Drop only those modes in the limit.
    rows=[]
    K=np.array([[1.,-.6],[.6,2.]])
    F=np.array([[.25],[.35]])
    target=entropy(block(F,K))
    for i in range(1,11):
        t=10.**i
        d=t**(-.5)
        J=np.array([[.3*d,.4],[-.1*d,-.3]])
        B=np.block([[K,J],[-J.T,np.diag([1/t,t])]])
        G=np.vstack([F,[[.2*d],[.5]]])
        v=entropy(block(G,B))
        err=max(abs(transfer(G,B,s).item()-transfer(F,K,s).item()) for s in (.1,.8,9.))
        assert err<2./t and target<v<3.
        rows.append(dict(t=t,cost=v,kept_cost=target,max_change=err))
    csvwrite("rates",rows)
    return dict(escape_error=err,kept_cost=target)
