"""Rebuild rational feasible controls. Certification from saved inputs needs only certify.py."""
from fractions import Fraction as F
from pathlib import Path
import json
from certify import A,B,C,certify


def construct(m,n):
    """Floating generation only. The certificate does not rely on convergence."""
    import numpy as np
    from scipy.special import logit
    from scipy.optimize import root
    r=np.array([1.,2.])
    zq=[F(round(10**13*m**(i/n-1)),10**13) for i in range(n+1)]
    zq[0]=F(1,m)
    z=np.array(list(map(float,zq)))
    powers=z[:,None]**r
    d=np.diff(powers,axis=0)
    width=np.diff(np.log(z))
    rhs=.3-.5*powers[0]
    # A clipped affine seed with the desired two moments.
    mid=(z[1:]+z[:-1])/2
    seed=root(lambda x:d.T@np.clip(x[0]+x[1]*mid,.1,.5)-rhs,np.array([.1,.2]))
    v=np.clip(seed.x[0]+seed.x[1]*mid,.1,.5)
    def grad(v):
        l=logit(v)
        p=(.5*powers[0]+np.cumsum(v[:,None]*d,axis=0))/powers[1:]
        jumps=np.diff(np.vstack(([.5,.5],p)),axis=0)
        g=np.diff(np.r_[l,0])[:,None]/powers[1:]
        return .5*(jumps.sum(axis=1)/(v*(1-v))-(d*np.cumsum(g[::-1],axis=0)[::-1]).sum(axis=1))
    def fun(x):
        v=x[:n]
        g=(grad(v)-d@x[n:])/width
        return np.r_[v-np.clip(v-.05*g,.1,.5),d.T@v-rhs]
    x=root(fun,np.r_[v,np.linalg.lstsq(d,grad(v),rcond=None)[0]],options={'xtol':2.e-12})
    err=max(abs(x.fun))
    assert err<1.e-9, (m,n,err)
    uq=[F(round(v*10**12),10**12) for v in x.x[:n]]
    lam=[F(round(v*10**12),10**12) for v in x.x[n:]]
    # Restore both terminal equations exactly on two distinct interior cells.
    da=[b-a for a,b in zip(zq,zq[1:])]
    db=[b*b-a*a for a,b in zip(zq,zq[1:])]
    free=[k for k in range(n) if F(11,100)<uq[k]<F(49,100)]
    i,j=free[0],free[-1]
    e=B-C*zq[0]-sum(x*y for x,y in zip(uq,da))
    f=B-C*zq[0]**2-sum(x*y for x,y in zip(uq,db))
    det=da[i]*db[j]-da[j]*db[i]
    uq[i]+=(e*db[j]-f*da[j])/det
    uq[j]+=(f*da[i]-e*db[i])/det
    return zq,uq,lam


def generate():
    rows=[]
    for m in (5,8,16,32,128):
        z,u,lam=construct(m,1280 if m==8 else 512)
        rows.append(dict(m=m,z=list(map(str,z)),u=list(map(str,u)),lam=list(map(str,lam))))
    Path('pulses.json').write_text(json.dumps(rows,indent=1)+'\n',encoding='utf-8',newline='\n')
    return certify()


if __name__=='__main__':
    generate()
