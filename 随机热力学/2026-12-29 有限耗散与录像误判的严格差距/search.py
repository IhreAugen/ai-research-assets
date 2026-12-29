"""A mixture of boxes centred on the sticky site, calibrated exactly in M."""
from math import pi, exp, log
import numpy as np
from scipy.optimize import minimize
def density(z,w,p):
    # widths sorted, whole circle component is b, 0<w<h=z/2
    W=np.maximum.outer(w,w)
    V=np.minimum.outer(w,w)
    lower=z-2*W
    u=np.exp(-2*(W-V))*(-np.expm1(-2*lower))*(-np.expm1(-4*V))/(-np.expm1(-2*z))/2
    C=z/(4*W*V)*(2*V-u)-1
    assert C.min()>0
    v=p/np.sqrt(p@C@p)
    pp=(1-v.sum())
    delta=np.diff(np.r_[0.,w,z/2])
    rho=pp+np.r_[np.cumsum((v*z/(2*w))[::-1])[::-1],0.]
    assert abs(2*(delta@rho)-z)<1.e-7
    return delta,rho,pp,v
def floq(y,delta,rho):
    # transfer half length
    u=np.ones_like(y)
    v=np.zeros_like(y)
    j=np.zeros_like(y)
    r=np.ones_like(y)
    for d,R in zip(delta,rho):
        k=(1-y*R)
        t=np.sqrt(abs(k))*d
        c=np.where(k<0,np.cos(t),np.cosh(t))
        s=np.where(k<0,np.sin(t),np.sinh(t))/t*d
        u,v,j,r=c*u+s*j,c*v+s*r,k*s*u+c*j,k*s*v+c*r
    return u*r+v*j
def probes(z,w,p,a,N=7,J=240,L=20):
    d,r,b,v=density(z,w,p)
    if b<0:return b
    grid=np.linspace(.00025,L/a,J)
    c=np.cos(pi*(np.arange(N)+.5)/N)
    f=floq(grid,d,r)
    il,jj=np.where((f[:-1,None]-c)*(f[1:,None]-c)<0)
    lo,hi=grid[il],grid[il+1]
    sign=f[il]-c[jj]
    for _ in range(43):
        md=(hi+lo)*.5
        go=(floq(md,d,r)-c[jj])*sign>0
        lo=np.where(go,md,lo)
        hi=np.where(go,hi,md)
    obj=2/(N*z)*np.sum(np.exp(-a*md)/md)
    return obj
def solve(a,z,ws,ps,k=140):
    n=len(ws)
    def decode(x):
        W=np.exp(x[1:n+1])
        p=np.r_[1.,np.exp(x[n+1:])]
        return exp(x[0]),np.cumsum(W),p/sum(p)
    def fun(x):
        z,w,p=decode(x)
        if z<1.92 or w.max()>z/2-.01 or z>150: return 1.
        val=probes(z,w,p,a,N=max(1,round(11/z)),J=max(301,round(40*z)),L=20)
        return -val if val>0 else -.9*best[0]-val
    xx=np.log(np.r_[z,np.diff(np.r_[0,ws]),np.array(ps[1:])/ps[0]])
    best=[probes(z,np.array(ws),np.array(ps),a,N=10,J=701)]
    sol=minimize(fun,xx,method='Nelder-Mead',options=dict(maxiter=k,xatol=1.e-5,fatol=1.e-10))
    z,w,p=decode(sol.x)
    print(a,best,-sol.fun,z,w,p,density(z,w,p)[2],probes(z,w,p,a,15,12000,36),flush=True)
if __name__=="__main__":
    for a,z,w,p in [(1,2.24,[.012,.055,.24],[.65,.25,.10]),(2,5.,[.09,.27,.72],[.2,.5,.3]),(4,22.,[.1,.31,.73],[.2,.5,.3]),(6,68.,[.1,.32,.6],[.33,.5,.17])]:
        solve(a,z,w,p,k=235)
