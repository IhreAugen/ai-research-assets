"""Exploratory finite labelled cycles at unit horizon rate, full phase folding."""
import csv, json
from math import tanh,cosh,sinh,sqrt,pi
import numpy as np
from scipy.optimize import brentq
def law(mu,channels,h,N=256):
    n=len(mu)
    M=np.diag(mu)
    z=(np.arange(N)+.5)*2*pi/N
    A=np.broadcast_to(M,(N,n,n)).astype(complex).copy()
    C=(M-np.outer(mu,mu))/2
    sig=0.
    for i,j,l,J in channels:
        t=l*h
        if l>0:
            p=tanh(t)
            f,g=J*(1+p)/(2*p),J/(np.expm1(2*t))
        else: f=g=J
        sig+=2*t*(f-g)
        d=np.zeros(n)
        d[i]=f
        d[j]=-g
        C+=np.outer(d,d)/(f+g)
        A[:,i,i]+=f
        A[:,j,j]+=g
        w=sqrt(f*g)*np.exp(1j*z*l)
        A[:,i,j]-=w
        A[:,j,i]-=np.conj(w)
    vals=np.einsum('i,qij,j->q',mu,np.linalg.inv(A),mu).real
    x=mu@np.linalg.solve(C,mu)
    b=(vals*(sinh(h)/(cosh(h)-np.cos(z)))).mean()
    return b,x,sig
def ring(x,sig):
    a=x*sig/2
    t=brentq(lambda v:v/tanh(v)-a,1e-14,a+1)
    return 1-1/sqrt(1+2*x+(x*tanh(t))**2)
def test(seed=5177,nrun=3000):
    rng=np.random.default_rng(seed)
    rows=[]
    for i in range(nrun):
        n=rng.integers(2,7)
        h=np.exp(rng.uniform(-1.25,.6))
        g=rng.exponential()
        mu=rng.dirichlet(np.ones(n)*(.4+g))
        v=np.exp(rng.uniform(-4,3))/n
        edges=[(k,(k+1)%n,int(rng.integers(1,4) if g>.35 else 1),v) for k in range(n)]
        group=i%3
        if group==1:
            n2=int(rng.integers(2,n+1))
            vs=rng.permutation(n)[:n2]
            J=v*np.exp(rng.uniform(-3,3))
            edges+=[(k,l,int(rng.integers(1,5)),J) for k,l in zip(vs,np.roll(vs,-1))]
        elif group==2:
            j,k=rng.permutation(n)[:2]
            edges+=[(j,k,0,v*np.exp(rng.uniform(-2,5)))]
        b,x,s=law(mu,edges,h,128)
        b2,x,s=law(mu,edges,h,512)
        target=ring(x,s)
        inputs=[float(h),list(map(float,mu)),[[int(a),int(k),int(l),float(w)] for a,k,l,w in edges]]
        rows.append(dict(seed=seed,case=i,group=group,n=n,x=x,s=s,b128=b,
              b512=b2,ring=target,excess=b2-target,residual=abs(b2-b),
              input_h_masses_edges=json.dumps(inputs,separators=(',',':'))))
    with open('networks.csv','w',encoding='utf8',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    for k in range(3):
        group=[r for r in rows if r['group']==k]
        print('group',k,len(group),'max excess',max(r['excess'] for r in group),
            'max change',max(r['residual'] for r in group),
            'above at 1.e-11',sum(r['excess']>1.e-11 for r in group))
if __name__=='__main__':
    test()
