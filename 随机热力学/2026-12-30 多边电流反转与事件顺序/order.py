"""Stationary physical fluxes, exact inverses and information rates.
Rows are departure states. All elementary matrix operations use FLINT rationals.
"""
from flint import fmpq as Q, fmpq_mat as Mat, arb as Ball, ctx
from itertools import combinations
from pathlib import Path
import csv
import json
ctx.prec=256
BASE=Path(__file__).resolve().parent

def emit(name,rows):
    assert rows and all(list(r)==list(rows[0]) for r in rows)
    with (BASE/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
def record(name,data):
    (BASE/(name+'.json')).write_text(json.dumps(data,indent=2,ensure_ascii=False,
        allow_nan=False,sort_keys=True)+'\n',encoding='utf8',newline='\n')
def grid(x,p=12):
    """Integer endpoints in units 10^-p. Round both ways, rejecting wide balls."""
    scaled=Ball(x)*10**p
    lo=int(scaled.lower().floor().unique_fmpz())
    hi=int(scaled.upper().ceil().unique_fmpz())
    assert hi-lo<=2
    return lo,hi
def decimal(z,p=12):
    return ('-' if z<0 else '')+str(abs(z)//10**p)+'.'+str(abs(z)%10**p).zfill(p)
def pair(name,val,p=12):
    lo,hi=grid(val,p)
    return {name+'_lo':decimal(lo,p),name+'_hi':decimal(hi,p)}
def fmt(x):
    return decimal(grid(x,15)[0],15)
def D(x,y):
    if not x:
        return Ball(y)
    assert y>0
    return Ball(x)*Ball(x/y).log()+Ball(y-x)
def msum(Y):
    return [sum(row,Q(0)) for row in Y.tolist()]
def edges(Y):
    return [(i,j) for i in range(Y.nrows()) for j in range(Y.ncols()) if Y[i,j]]
def sym(Y):
    return sum((Ball(Y[i,j]-Y[j,i])*Ball(Y[i,j]/Y[j,i]).log()
                for i,j in combinations(range(Y.nrows()),2) if Y[i,j]),Ball(0))
def diag(d):
    A=Mat(len(d),len(d))
    for i,x in enumerate(d):
        A[i,i]=x
    return A
def sub(A,E,B):
    return Mat([[A[i,j] for j in B] for i in E])
def plus(A,i,j,c,d):
    assert i!=j and c>0 and d>0
    A[i,j]+=c
    A[j,i]+=d
def verify_support(F,U):
    n=F.nrows()
    assert F.ncols()==U.nrows()==U.ncols()==n and edges(U)
    for A,B in ((F,U),(U,F)):
        for i,j in edges(A):
            assert i!=j and A[i,j]>0 and A[j,i]>0 and not B[i,j]
    assert msum(F+U)==msum((F+U).transpose())
    seen={0}
    for _ in range(n):
        seen.update(j for i,j in edges(F+U) if i in seen)
    assert len(seen)==n
def trace(F,b):
    """Off-diagonal hidden trace, computed independently by elimination."""
    A=F.tolist()
    for k,v in enumerate(b):
        if v:
            continue
        d=sum(A[k])
        assert d>0
        for i in range(len(b)):
            if A[i][k]:
                for j in range(len(b)):
                    if i!=j and A[k][j]:
                        A[i][j]+=A[i][k]*A[k][j]/d
        for i in range(len(b)):
            A[i][k]=A[k][i]=Q(0)
    return Mat(A)
def terminal(F,a,b):
    d=[x+y for x,y in zip(msum(F),b)]
    assert d==[x+y for x,y in zip(msum(F.transpose()),a)]
    G=(diag(d)-F).inv()
    P=diag(a)*G*diag(b)
    assert msum(P)==a and msum(P.transpose())==b
    R=sum((Ball(P[i,j])*Ball(G[i,j]/G[j,i]).log() for i,j in edges(P)),Ball(0))
    return G,P,R
def order(F,U,full=True):
    verify_support(F,U)
    n=U.nrows()
    b=msum(U)
    a=msum(U.transpose())
    E=[i for i,x in enumerate(b) if x]
    G,P,R=terminal(F,a,b)
    T=trace(F,b)
    M=sub(G,E,E).inv()
    assert M==sub(diag([x+y for x,y in zip(msum(T),b)])-T,E,E)
    V=sym(U)
    S=V+R
    if full:
        # Construct event pairs without grouping by gap endpoints.
        word=Ball(0)
        for i,j in edges(U):
            for k,l in edges(U):
                w=U[i,j]*G[j,k]*U[k,l]
                if w:
                    z=U[l,k]*G[k,j]*U[j,i]
                    word+=Ball(w)*Ball(w/z).log()
        assert (word-V-S).contains(0)
        J=sum((Ball(a[i]-b[i])*Ball(a[i]/b[i]).log() for i in E),Ball(0))
        assert (sym(P)-J-R).contains(0)
    for gap in (R,sym(T)-R,sym(F)-sym(T)):
        assert gap.contains(0) or gap>0
    return G,P,T,V,R,S
def hits(G,P):
    n=G.nrows()
    for k in range(n):
        u=v=Q(0)
        for i,j in edges(P):
            prob=(G[i,k]*G[k,j])/(G[k,k]*G[i,j])
            assert 0<=prob<=1
            u+=P[i,j]*prob
            v+=P[j,i]*prob
        assert u==1/G[k,k] and v>0
        yield u,v,D(v,u)
def marker(G,a,b,k):
    val=Ball(0)
    mass=Q(0)
    rt=Q(0)
    for i in range(len(a)):
        for j in range(len(b)):
            w=a[i]*G[i,k]*G[k,j]*b[j]
            if w:
                t=G[k,i]*G[j,k]*G[i,j]/(G[i,k]*G[k,j]*G[j,i])
                mass+=w
                rt+=w*t
                val+=Ball(w)*D(Q(1),t)
    assert mass==1
    return val,rt
