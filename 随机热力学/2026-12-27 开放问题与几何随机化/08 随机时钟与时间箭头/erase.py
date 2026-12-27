"""Reproducible CPU checks for the blind-clock paper.
Run 'python erase.py' with numpy, scipy, matplotlib and mpmath installed.
No trajectory simulation is needed. Arrows correspond to row generators.
"""
import os
for _key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[_key]='3'
from math import pi,exp,cos,sin,sinh,cosh,sqrt,asinh,log
from pathlib import Path
from itertools import product
import json
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq,linprog
import mpmath as mp
HERE=Path(__file__).resolve().parent
hc=asinh(.5)

def stationary(Q):
    n=Q.shape[0]
    return np.linalg.solve(Q.T+np.ones((n,n)),np.ones(n))

def triangle(h):
    Q=np.zeros((3,3))
    for i,k in enumerate((1.,1.,2.)):
        j=(i+1)%3
        Q[i,j],Q[j,i]=k*exp(h),k*exp(-h)
    return Q-np.diag(Q.sum(1))

def rates(h):
    return 4*cosh(h),4*sinh(h)**2-1

def transition(Q,p,h,t):
    H=np.eye(3)-np.tile(p,(3,1))
    a,D=rates(h)
    if abs(D)<1.e-14:c,b=1.,t
    elif D>0:
        w=sqrt(D)
        c,b=cos(w*t),sin(w*t)/w
    else:
        w=sqrt(-D)
        c,b=cosh(w*t),sinh(w*t)/w
    return np.tile(p,(3,1))+exp(-a*t)*(c*H+b*(Q+a*H))

def kl(p,K):
    x=p[:,None]*K
    i,j=np.triu_indices(len(p),1)
    a,b=x[i,j],x[j,i]
    return float(np.sum((a-b)*np.log1p((a-b)/b)))

def triangle_checks():
    errors=[]
    for h in (0.,.1,hc, .75,1.,1.6):
        Q=triangle(h)
        p=stationary(Q)
        for t in np.geomspace(.0001,3.,18):
            errors.append(float(np.max(np.abs(transition(Q,p,h,t)-expm(t*Q)))))
    assert max(errors)<1.e-12
    h=1.
    Q=triangle(h)
    p=stationary(Q)
    a,D=rates(h)
    w=sqrt(D)
    T=pi/w
    d=.15*T
    q=1/(1+exp(2*a*d))
    K1,K2=expm((T-d)*Q),expm((T+d)*Q)
    M=q*K1+(1-q)*K2
    assert kl(p,M)<1.e-26
    b=1/(1+exp(a*T))
    t0=.16
    K=b*expm(t0*Q)+(1-b)*expm((t0+T)*Q)
    assert np.max(abs(K-p[None,:]))<1.e-13
    criterion=np.linalg.eigvals(expm(T*Q))
    assert np.max(np.sort(criterion.real)[:2])<0
    F=np.diag(p)@expm(T*Q)
    A=np.diag(p)@Q-Q.T@np.diag(p)
    val=np.triu(A*A/F,1).sum()*np.exp(-2*a*T)
    scale=[]
    for eps in (1.e-2,1.e-3,1.e-4,1.e-5):
        z=kl(p,expm((T+eps)*Q))/(eps**2*val)
        scale.append([eps,z])
    assert abs(scale[-1][1]-1)<.001
    return dict(max_propagator_error=max(errors),h=h,critical_h=hc,affinity=6*h,
        actual_rate=kl(p,Q),first_zero=T,negative_eigenvalue=-exp(-a*T),
        short_t=T-d,long_t=T+d,prob_short=q,kl_tagged=q*kl(p,K1)+(1-q)*kl(p,K2),
        kl_erased=kl(p,M),iid_min_lag=t0,iid_short_prob=b,
        iid_max_error=np.max(abs(K-p[None,:])),quadratic_coefficient=val,ratios_to_quadratic_prediction=scale)

def mixed_mode():
    # A non-normal generator with one real and two complex nontrivial eigenvalues.
    e=np.array([1,-1,1,-1.])/2
    f=np.array([1,-1,-1,1.])/2
    g=np.array([1,1,-1,-1.])/2
    H=np.eye(4)-np.ones((4,4))/4.
    a,eta=2.6,.2
    def gen(b):
        return (-a*H+np.outer(f,e)-np.outer(e,f)
                -b*np.outer(g,g)+eta*np.outer(e,g))
    b=.2
    Q=gen(b)
    d=brentq(lambda d:cos(d)-exp(-2*pi*b)*cosh(b*d),0,pi/2,xtol=1.e-14)
    q=1/(1+exp(2*a*d))
    U,V=expm((2*pi-d)*Q),expm((2*pi+d)*Q)
    B=q*U+(1-q)*V
    r=q*exp(-(a+b)*(2*pi-d))+(1-q)*exp(-(a+b)*(2*pi+d))
    assert np.min(Q[~np.eye(4,dtype=bool)])>.04 and np.max(abs(stationary(Q)-.25))<1.e-12
    assert np.max(abs(B-(np.ones((4,4))/4+r*H)))<1.e-13
    # Reverse the order of real decay rates to make erasure impossible.
    # For a uniform time grid, directly test linear feasibility, scaling
    # each column by a positive factor to remove exponential decay.
    status={}
    for beta in [b,0.,-b]:
        t=np.arange(1,97)*pi/24
        vals=np.array([np.sin(t),np.cos(t)-np.exp(-beta*t)])
        mat=np.vstack([np.ones(len(t)),vals])
        lp=linprog(np.zeros(len(t)),A_eq=mat,b_eq=[1.,0.,0.],bounds=(0,None),method='highs')
        status[str(beta)]=bool(lp.success)
    assert status=={'0.2':True,'0.0':True,'-0.2':False}
    return dict(lag1=2*pi-d,lag2=2*pi+d,p_short=q,remaining_correlation=r,
        nonnormality=np.linalg.norm(Q@Q.T-Q.T@Q),max_operator_error=np.max(abs(B-(np.ones((4,4))/4+r*H))),
        individual_skews=[np.linalg.norm(V-V.T),np.linalg.norm(U-U.T)],
        feasible_on_test_grid=status)

def speed_bound():
    # Discretized linear programs are independent of the supporting inequality.
    # Weights are probabilities on a grid containing pi.
    means=[]
    for c in [0.,.1,.3,.7,1.,2.,3.]:
        x=np.arange(0,1201)*(pi/240)
        z=np.exp((-c+1j)*x)
        A=np.array([np.ones(len(x)),z.real,z.imag])
        r=linprog(x,A_eq=A,b_eq=[1.,0.,0.],bounds=(0,None),method='highs',
                  options={'primal_feasibility_tolerance':1.e-10,'dual_feasibility_tolerance':1.e-10})
        assert r.success
        pred=pi/(1+exp(-c*pi))
        assert abs(r.fun-pred)<1.e-7
        means.append([c,pred,r.fun])
    # Check the pointwise certificate also away from a grid with its equality cases.
    mp.mp.dps=55
    worst=mp.mpf(1)
    for c in map(mp.mpf,['0','.000001','.01','.2','1','3','8','18']):
        M=mp.pi/(1+mp.exp(-c*mp.pi))
        for j in range(2001):
            x=mp.pi*j/375
            u=x-M+mp.exp(-c*x)*(M*mp.cos(x)+(c*M+mp.exp(c*mp.pi))*mp.sin(x))
            worst=min(worst,u)
    assert worst>-mp.mpf('1.e-45')
    # Make sure each of the first m derivatives vanishes for the optimal width law.
    residual=mp.mpf(0)
    for m in range(1,9):
        c=mp.mpf('0.38')
        prob=1/(1+mp.exp(-c*mp.pi))
        for k in range(m):
            v=mp.fsum(mp.binomial(m,j)*prob**j*(1-prob)**(m-j)*(mp.pi*j)**k*
                      mp.exp((-c+mp.j)*mp.pi*j) for j in range(m+1))
            residual=max(residual,abs(v))
    assert residual<mp.mpf('1.e-40')
    return dict(lp_conditional_means=means,certificate_grid_min=str(worst),moment_residual=str(residual))

def run():
    out={'triangle':triangle_checks(),'mixed':mixed_mode(),'speed':speed_bound()}
    (HERE/'erase_results.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(json.dumps(out,indent=2))
    return out
if __name__=='__main__':run()
