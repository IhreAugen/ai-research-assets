"""Interval check using jump counts, with exact arithmetic, no Fourier transform.
Python 3.10+, SymPy. All rates and likelihood ratios below are rational.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json
from sympy import Matrix


def solve(a,b):
    """Small rational solve, using exact integer elimination."""
    return [Q(int(v.p),int(v.q)) for v in Matrix(a).inv()*Matrix(b)]


def check(delta, lam, nmax):
    # Four vertices as in the split example but with h=log 2.
    # The likelihood ratio for a jump with signed mark m is exactly 4**m.
    p=[Q(1,10), Q(1,10)+delta, Q(2,10)-delta, Q(6,10)]
    data=[(0,1,1,Q(1,5)),(0,2,1,Q(2,5)),(1,3,2,Q(1,5)),
          (2,3,2,Q(2,5)),(3,0,3,Q(3,5)),(1,2,0,Q(1,10))]
    d=len(p)
    def mat():
        return [[Q(0) for _ in p] for _ in p]
    exits=[Q(0)]*d
    edges=[]
    C=mat()
    L=mat()
    rhs=[Q(0)]*d
    jmark=Q(0)
    pairs=[]
    for i,j,m,J in data:
        v=J/(4**m-1) if m else J
        u=v*4**m
        pairs.append((i,j,m,u,v))
        for u0,v0,m0,t0 in [(i,j,m,u),(j,i,-m,v)]:
            rate=t0/p[u0]
            exits[u0]+=rate
            edges.append((u0,v0,m0,rate))
            L[u0][u0]-=t0
            L[u0][v0]+=t0
            rhs[u0]+=m0*t0
        jmark+=m*(u-v)
        C[i][i]+=u*u/(u+v)
        C[j][j]+=v*v/(u+v)
        C[i][j]-=u*v/(u+v)
        C[j][i]-=u*v/(u+v)
    assert all(sum(col)==0 for col in zip(*L))
    for i in range(d):
        rhs[i]-=jmark*p[i]
        for j in range(d):
            L[i][j]=p[i]*p[j]-L[i][j]
            C[i][j]+=lam*p[i]*((i==j)-p[j])/2
    P=sum(x*y for x,y in zip(p,solve(C,p)))
    f=solve(L,rhs)
    Ps=sum((u+v)*(m+f[j]-f[i])**2 for i,j,m,u,v in pairs)/jmark**2
    # Independent jump enumeration. Each step propagates probabilities of
    # state and accumulated mark, without imposing any tilt.
    dw=[1/(a+lam) for a in exits]
    steps=[(i,j,m,r*dw[i]) for i,j,m,r in edges]
    W=mat()
    for i,j,m,q in steps:
        W[i][j]+=q*Q(2)**(-m)
    v=solve([[(i==j)-W[i][j] for j in range(d)] for i in range(d)],dw)
    assert min(v)>0  # W v < v certifies convergence
    T=lcm(*(q.denominator for i,j,m,q in steps))
    H=lcm(*(q.denominator for q in dw))
    Z=lcm(*(q.denominator for q in p))
    weights=[int(q*H) for q in dw]
    run=[int(q*Z) for q in p]
    exact_steps=[(i,j,m,int(q*T)) for i,j,m,q in steps]
    mass=[[q] for q in run]
    numerator=0
    suffix=v
    for n in range(nmax):
        r=3*n
        # Within every jump sector stationarity pairs the two orientations.
        # Negative-entropy intervals count twice. Ties count once.
        contribution=sum(w*(2*sum(a[:r])+a[r]) for a,w in zip(mass,weights))
        numerator=numerator*T+contribution
        suffix=[sum(q*x for q,x in zip(row,suffix)) for row in W]
        if n+1==nmax:
            break
        nex=[[0]*(2*r+7) for _ in p]
        for i,j,m,q in exact_steps:
            z=nex[j]
            for k,w in enumerate(mass[i],m+3):
                z[k]+=q*w
        mass=nex
    lo=Q(numerator,Z*H*T**(nmax-1))
    err=sum(q*x for q,x in zip(p,suffix))
    assert 0<err<Q(1,10**12)
    hi=lo+err
    # The upper bound uses only  min(1,4**(-k)) <= 2**(-k).
    if not lam:
        if not delta:
            assert lo<=P<=hi and P==Ps
        else:
            assert hi<P<Ps
    else:
        assert lam*hi < lam*P/(1+lam*P)
    def box(y,up=False):
        scale=10**17
        k=-((-y*scale)//1) if up else (y*scale)//1
        return str(k//scale)+'.'+str(k%scale).zfill(17)
    a=lam if lam else Q(1)
    return dict(delta=str(delta),rate=str(lam),included_sectors=nmax,
        quantity='b_lambda' if lam else 'tau',interval=[box(a*lo),box(a*hi,True)],
        precision_cost=str(P),entropy_cost_long=str(Ps),mark_rate=str(jmark),
        tail_upper=box(a*err,True))


if __name__=='__main__':
    rows=[check(d,l,144) for d in [Q(0),Q(3,20)] for l in [Q(0),Q(7,10)]]
    out=json.dumps(rows,indent=2)
    print(out)
    Path(__file__).with_name('certified.json').write_text(out+'\n',encoding='utf8')
