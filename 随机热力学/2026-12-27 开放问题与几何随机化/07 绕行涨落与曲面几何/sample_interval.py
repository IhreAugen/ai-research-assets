"""Finite-trajectory confidence interval. Usage: read the accompanying README.
All entries of U must be orthonormal harmonic winding increments, one block per
row. This implementation never projects an inconsistent interval to zero.
"""
import numpy as np
import math
from lag_repair import repair,error_cost

def confidence(U,dt,m,n,Q,gap,xi=.05):
    """Return a conservative interval under the assumptions of Appendix A.
    Q is a verified upper bound on p/r, gap a verified lower bound on the
    positive spectrum of -Delta/2. Parameters m,n fixed independently of U.
    """
    x=np.asarray(U,dtype=float)
    if x.ndim!=2 or x.shape[1]%2 or x.shape[1]<2 or not np.all(np.isfinite(x)):
        raise ValueError('U must be finite, with d=2p columns')
    if not (dt>0 and gap>0 and Q>0 and 0<xi<1 and n>=0 and n+1<=m<len(x)):
        raise ValueError('invalid parameters')
    N,d=len(x)-m,x.shape[1]
    y=np.einsum('ij,ij->i',x,x)
    w=y/d-dt
    a=[np.mean(np.einsum('ij,ij->i',x[:N],x[k:k+N])**2-y[:N]*y[k:k+N]/d) for k in range(1,m+1)]
    t=[w[:N]@w[k:k+N]/N for k in range(1,n+2)]
    q=d*(d+2)/2
    f=(y[:N]@y[:N])/(2*N)-q*dt**2
    e=-math.expm1(-gap*dt)
    M8=105*d**4*(Q*dt)**4
    M=max(M8,8*(M8/d**4+dt**4))
    eps=math.sqrt((m+n+2)*M/(N*xi)*(1+2*m+2/e))
    tail=math.exp(-gap*dt)/e
    def bracket(err):
        s=sum(a)
        slack=err*error_cost(n)
        low=s-m*err+.5*(repair(a,n)-slack)
        high=s+m*err+max(0.,a[-1]+err)*tail+.5*(f+.5*err-q*(repair(t,n)-slack))
        return math.pi/dt*low,math.pi/dt*high
    return dict(interval=bracket(eps),uncorrected=bracket(0.),epsilon=eps,
                shape_lags=a,trace_lags=t,full_blocks=N,confidence=1-xi)

if __name__=="__main__":
    # Flat unit square torus, d=2, Q=1, gap=2*pi^2, exact phi=0.
    seed=271226
    dt=.1
    x=np.random.default_rng(seed).normal(size=(50000,2))*np.sqrt(dt)
    r=confidence(x,dt,m=9,n=2,Q=1,gap=2*math.pi**2)
    print('Flat torus, KZ=0. Confidence interval intentionally conservative.')
    print(r['interval'],r['uncorrected'])
    assert r['interval'][0]<=0<=r['interval'][1]
    # Compare the memory-saving formula to an explicit tensor calculation.
    H=x[:,:,None]*x[:,None,:]
    Z=H-np.eye(2)*np.trace(H,axis1=1,axis2=2)[:,None,None]/2
    N=len(x)-9
    for k,ref in enumerate(r['shape_lags'],1):
        assert abs(ref-np.sum(Z[:N]*Z[k:k+N])/N)<1.e-14
    print('All tensor comparisons passed.')
