"""Single-cycle validation: symbolic determinants, numerical phase sums, path replay.

The spectral tests and path residuals in cycles.csv are floating diagnostics.
determinants.json records exact algebra on rational hyperbolic data.
"""
import csv,json
from math import exp,sqrt,pi,tanh,cosh
from collections import defaultdict
import numpy as np
from scipy.optimize import brentq
import sympy as sy

def exact(n):
    # a_i = exp(t_i), all matrix entries rational after diagonal similarity.
    a=[sy.Rational(2*i+5,i+3) for i in range(n)]
    mass=[sy.Rational(2*i+1,n*n) for i in range(n)]
    coth=[(t*t+1)/(t*t-1) for t in a]
    csch=[2*t/(t*t-1) for t in a]
    x,w=sy.symbols('z w')
    R=sy.zeros(n,n)
    for i in range(n):
        j=(i+1)%n
        R[i,i]=(coth[i]+coth[i-1])/(2*mass[i])-x
        R[i,j]=-csch[i]/(2*mass[i])*(w if j==0 else 1)
        R[j,i]=-csch[i]/(2*mass[j])*(1/w if j==0 else 1)
    P=sy.prod(s/(2*p) for s,p in zip(csch,mass))
    D=sy.cancel(R.det(method='domain-ge')/(2*P)+(w+1/w)/2)
    assert w not in D.free_symbols
    A=sy.prod(a)
    assert D.subs(x,0)==(A+1/A)/2
    assert sy.diff(D,x).subs(x,0)==-(A-1/A)/2
    assert sy.Poly(D,x).count_roots(0,sy.oo)==n
    for b in (sy.Rational(-3,4),sy.Rational(1,2),-1,1):
        assert sy.Poly(D-b,x).count_roots(0,sy.oo)==n
    # Homogeneous polynomial, closed gaps, compare exact phase determinants.
    a0=sy.Rational(7,4)
    h=(a0+1/a0)/2
    r=(a0-1/a0)/2
    T=sy.chebyshevt(n,h-x*r/n)
    Y=sy.zeros(n,n)
    for i in range(n):
        j=(i+1)%n
        Y[i,i]=n*h/r-x
        Y[i,j]=-n/(2*r)*(w if j==0 else 1)
        Y[j,i]=-n/(2*r)*(1/w if j==0 else 1)
    assert sy.cancel(Y.det(method='domain-ge')/(2*(n/(2*r))**n)+(w+1/w)/2-T)==0
    assert sy.diff(T,x).subs(x,0)==-(a0**n-a0**(-n))/2
    return dict(n=n,exp_t=list(map(str,a)),mass=list(map(str,mass)),
                coefficients_high_first=list(map(str,sy.Poly(D,x).all_coeffs())),levels=['-1','-3/4','0','1/2','1'])

def cycle(t,mu,branch):
    n=len(t)
    T=len(mu)
    m0=1-branch
    J=m0/sum(1/np.tanh(t))
    m=2*sum(t)*J
    v=brentq(lambda y:2*y*tanh(y)-m,0,m+4,xtol=2.e-15)
    F=np.zeros((T,T))
    for i in range(n):
        j=(i+1)%n
        F[i,j]=J/(1-exp(-2*t[i]))
        F[j,i]=F[i,j]-J
    if T>n:
        assert branch>0
        for l in range(n,T):
            v0=0 if l==n else l-1
            F[v0,l]=F[l,v0]=branch/(2*(T-n))
    assert abs(F.sum()-1)<1.e-14
    assert np.max(abs(F.sum(0)-F.sum(1)))<1.e-14
    return F,J,v

def phases(F,mu,n,phi):
    rate=F.sum(1)/mu
    H=-np.sqrt(F*F.T/np.outer(mu,mu))
    np.fill_diagonal(H,rate)
    H=np.tile(H,(len(phi),1,1)).astype(complex)
    H[:,n-1,0]*=np.exp(1j*phi)
    H[:,0,n-1]=H[:,n-1,0].conj()
    return H

def paths(F,mu,n,x):
    # Lift the integer winding. No spectral data are used.
    L=1.02*max(F.sum(1)/mu)
    f=F/mu[:,None]/L
    g=F.T/mu[:,None]/L
    np.fill_diagonal(f,1-f.sum(1))
    np.fill_diagonal(g,1-g.sum(1))
    start={(i,i,0):np.array([y,y]) for i,y in enumerate(mu)}
    adj=[[(j,int(i==n-1 and j==0)-int(i==0 and j==n-1),np.array([f[i,j],g[i,j]]))
            for j in range(len(mu)) if f[i,j]>0] for i in range(len(mu))]
    p=exp(-x*L)
    total=0.
    count=0
    while True:
        total+=p*sum(min(q) for q in start.values())
        if count>x*L and p*x*L/(count+1)/(1-x*L/(count+2))<2.e-15:
            return total,count
        nex=defaultdict(lambda:np.zeros(2))
        for (s,i,w),q in start.items():
            for j,k,r in adj[i]:
                nex[s,j,w+k]+=q*r
        start=nex
        count+=1
        p*=x*L/count

def inspect(t,mu,branch,x):
    n=len(t)
    T=len(mu)
    F,J,v=cycle(t,mu,branch)
    mesh=512
    phi=2*pi*(np.arange(mesh)+.5)/mesh
    H=phases(F,mu,n,phi)
    M=mu[:n].copy()
    M[0]+=sum(mu[n:])
    Hc=phases(F[:n,:n],M,n,phi)
    L=np.linalg.eigvalsh(Hc)
    Y=J/L
    a=t.mean()
    U=1/(n*(1/np.tanh(a)-np.cos((phi[:,None]+2*pi*np.arange(n)[None,:])/n)/np.sinh(a)))
    U=np.sort(U,axis=-1)[:,::-1]
    D=np.cumsum(Y-U,axis=1)
    assert abs(D[:,-1]).max()<4.e-12
    assert D[:,:-1].min()>-5.e-12
    tri=np.sinh(sum(t))/(np.cosh(sum(t))-np.cos(phi))
    assert max(abs(np.sum(Y,axis=-1)-tri))<4.e-12
    vals,vecs=np.linalg.eigh(H)
    P=np.zeros((T,n))
    for i in range(T):
        j=i if i<n else 0
        P[i,j]=sqrt(mu[i]/M[j])
    K=P@(J*np.linalg.inv(Hc))@P.T
    W=np.einsum('bij,bik,bkj->bj',vecs.conj(),K,vecs).real
    B=np.mean(np.sum(W*np.exp(-x*vals),axis=1))
    Bc=np.mean(np.sum(Y*np.exp(-x*L),axis=1))
    Ba=np.mean(np.sum(U*np.exp(-x*J/U),axis=1))
    B0=np.mean(np.exp(-x*(1-np.cos(phi)/cosh(v)))*np.sinh(v)/(np.cosh(v)-np.cos(phi)))
    direct,count=paths(F,mu,n,x)
    err=abs(B-direct)
    assert err<2.e-11
    assert B>=Bc-1.e-12 and Bc>=Ba-1.e-12 and Ba>=B0-1.e-12
    if branch:
        assert B>B0
    return dict(size=T,cycle=n,branch=branch,x=x,t=' '.join(map(str,t)),mass=' '.join(map(str,mu)),
                m=2*sum(t)*J,phase=B,paths=direct,last=count,absolute_diff=err,
                core=Bc,comparison=Ba,homogeneous=B0,partial_min=D[:,:-1].min())

def phase_grid():
    # Deterministic sweep, including rapidly escaping vertices.
    ncase=0
    smallest=1.
    gap=0.
    phases0=np.linspace(0.,pi,41)
    for n in range(3,17):
        for j in range(1,51):
            i=np.arange(1,n+1,dtype=float)
            t=.15+1.1*(1+np.sin(i*j*1.38))
            mu=(1.3+np.cos(i*1.07*j))
            if j%5==0:
                mu[0]=.001
            mu/=mu.sum()
            F,J,v=cycle(t,mu,0.)
            H=phases(F,mu,n,phases0)
            a=t.mean()
            L=np.linalg.eigvalsh(H)
            Y=J/L
            U=1/(n*(1/np.tanh(a)-np.cos((phases0[:,None]+2*pi*np.arange(n)[None,:])/n)/np.sinh(a)))
            D=np.cumsum(Y-np.sort(U,axis=-1)[:,::-1],axis=1)
            smallest=min(smallest,D[:,:-1].min())
            gap=max(gap,abs(D[:,-1]).max())
            ncase+=len(phases0)
    assert gap<1.e-9 and smallest>0
    return dict(cases=ncase,min_partial=smallest,max_trace_residual=gap)

def main():
    data=[exact(n) for n in range(3,10)]
    out=[]
    for n in (3,4,5,7):
        for branch in (0.,.18):
            for x in (.125,1.,4.,12.):
                i=np.arange(n)
                t=.85+.53*np.cos(i*1.81)
                M=1.05+.43*np.sin(np.arange(n+(2 if branch else 0))*1.71)
                out.append(inspect(t,M/M.sum(),branch,x))
    for n in (3,6):
        out.append(inspect(np.ones(n),np.ones(n)/n,0.,4.))
    with open('cycles.csv','w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=out[0],lineterminator='\n')
        w.writeheader()
        w.writerows(out)
    result=dict(exact=data,floating_sweep=phase_grid(),max_path_error=max(q['absolute_diff'] for q in out))
    with open('determinants.json','w',encoding='utf8',newline='\n') as f:
        json.dump(result,f,indent=1)
        f.write('\n')
    print('Exact periods',len(data),'phase and path pairs',len(out),result['max_path_error'],result['floating_sweep'])
if __name__=='__main__':
    main()
