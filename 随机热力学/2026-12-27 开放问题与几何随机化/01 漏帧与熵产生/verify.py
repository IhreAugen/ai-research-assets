"""Numerical checks for the research note. Requires Python 3 and NumPy.
All quantities use natural logarithms. No simulation or external data.
"""
import math
from math import log, exp, lgamma
import numpy as np

def wf_kernel(n, theta, alpha=0., rule="linear"):
    """Rows are the initial count, columns are the final count."""
    i = np.arange(n+1, dtype=float)
    x = i/n
    s, mu = alpha/n, theta/n
    if rule == "linear":
        p = x + s*x*(1-x) + mu*(1-2*x)
        q = (1-x) - s*x*(1-x) - mu*(1-2*x)
    elif rule == "fitness":
        p = mu + (1-2*mu)*(1+s)*x/(1+s*x)
        q = mu + (1-2*mu)*(1-x)/(1+s*x)
    else:
        raise ValueError(rule)
    p[0], q[0], p[-1], q[-1] = mu,1-mu,1-mu,mu
    assert min(p.min(),q.min())>0
    logp=np.log(p)
    logq=np.log(q)
    right=p>.5
    logp[right]=np.log1p(-q[right])
    logq[~right]=np.log1p(-p[~right])
    lb=np.array([lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1) for j in range(n+1)])
    lw=lb[None,:]+np.outer(logp,i)+np.outer(logq,n-i)
    P=np.exp(lw)
    z=P.sum(1)
    assert max(abs(z-1)) < 1e-9
    P/=z[:,None]
    return P,lw-np.log(z)[:,None]

def wf_invariant(P):
    """Censor at {0,n} first to remove ill conditioning in the rare-mutation limit."""
    ix=[0,len(P)-1]
    B=P[np.ix_(ix,ix)]
    R=np.linalg.solve((np.eye(len(P)-2)-P[1:-1,1:-1]).T, P[ix,1:-1].T).T
    H=B+R@P[1:-1,ix]
    y=np.array([H[1,0],H[0,1]])
    pi=np.r_[y[0],y@R,y[1]]
    pi/=pi.sum()
    assert np.all(pi>0) and np.max(abs(pi@P-pi))<5e-11
    return pi

def epr(pi,P,L=None,parts=False):
    """Stable Jeffreys sum. For m>1 tiny tails may underflow, flag significant terms."""
    if L is None:
        good=(P>0)&(P.T>0)
        assert np.sum(np.where(good,0.,pi[:,None]*P))<1.e-70
        L=np.where(good,np.log(np.where(good,P,1.)),0.)
    F=pi[:,None]*P
    logF=np.log(pi)[:,None]+L
    J=(F-F.T)*(logF-logF.T)
    assert J.min()>-1.e-18
    if parts:return J
    return J.sum()/2.

def gw(n):
    """Partial sum of the universal constant: kappa=sum prod(q_r) - 1."""
    t=1.
    prod=1.
    y=-1.
    for _ in range(n):
        t=-math.expm1(-t)
        prod*=1-t
        y+=prod
    return y

def verify_wf(n,theta,alpha=0.,rule="linear"):
    P,L=wf_kernel(n,theta,alpha,rule)
    pi=wf_invariant(P)
    b=pi[0]+pi[-1]
    i=np.arange(n+1)
    J=epr(pi,P,L,True)
    a=J.sum()/2
    v=epr(pi,P@P)
    assert v<=2*a+1.e-11
    # Compare the flux coefficient, the exact trapezoid formula and the stationary pair entropy.
    incoming=pi@(i*P[:,0]+(n-i)*P[:,-1])
    beta=incoming/(b*theta)-1
    ell=(L[:,1]-L[:,0])-math.log(n)
    trap=np.sum((pi[:,None]*P)*(i[None,:]-i[:,None])*(ell[:,None]+ell[None,:]))
    assert abs(trap-a)<max(2.e-8*a,5.e-25), (trap,a)
    d=J[0,2:-1].sum()+J[-1,1:-2].sum()+J[0,-1]
    return [n,theta,alpha,rule,b/(n**(-2*theta)),beta,a/(theta*n**(-2*theta)*log(1/theta)),v/(theta*n**(-2*theta)),v/(2*a),d/a]

def wf_table():
    print("Poisson critical-branching partial sums",*[gw(n) for n in (10**3,10**4,10**5,10**6)])
    print("N theta alpha rule B/N^(-2theta) incoming_coeff sigma1_scaled sigma2_scaled sigma2/(2sigma1) boundary_fraction")
    for n,theta,alpha,rule in ([(n,1.e-10,0.,'linear') for n in [16,64,256,512,1024]]+
                    [(256,t,0.,'linear') for t in [.1,.01,.001,1.e-5,1.e-15,1.e-25]]+
                    [(512,1.e-12,a,r) for a in [-4.,1.,7.] for r in ('linear','fitness')]):
        ans=verify_wf(n,theta,alpha,rule)
        print(*ans[:4],*[f"{x:.9f}" for x in ans[4:]])

if __name__=='__main__':wf_table()
