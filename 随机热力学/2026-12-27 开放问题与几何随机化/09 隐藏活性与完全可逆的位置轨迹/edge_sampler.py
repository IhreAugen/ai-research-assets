#!/usr/bin/env python3
"""Rare-trajectory estimate of the finite-amplitude position entropy rate.

This is a direct simulation of the two filters, started around an
importance-weighted stationary time. It does not evaluate a perturbative
Green coefficient. See the numerical appendix of activation.pdf.
Run python edge_sampler.py for a pilot, or --all for the published tables.
CPU only. At most four workers.
"""
import os
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS",
             "NUMEXPR_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
    os.environ[name]="1"
os.environ["NUMBA_NUM_THREADS"]="4"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"

import math
from pathlib import Path
import argparse
import platform
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.special import expn,logsumexp
import numba
from numba import njit,prange

OUT=Path(__file__).resolve().parent
EDGE=.75
SMOOTH=.02


@njit
def tridiag(d,h,a,C,g):
    # Dirichlet x[0]=0, Neumann x[-1]=x[-2]. Excluding the two endpoints
    # gives a strictly diagonally dominant matrix with nonpositive off-diagonals.
    m=len(a)
    x=np.zeros(m)
    u=np.zeros(m)
    q=d/h**2
    for i in range(1,m-1):
        left=q-a[i]/(2*h)
        right=q+a[i]/(2*h)
        if min(left,right)<0: raise ValueError("Refine the spatial mesh.")
        diag=2*q+C[i]-left*u[i-1]
        if i==m-2: diag-=right
        u[i]=right/diag
        x[i]=(left*x[i-1]-g[i])/diag
    for i in range(m-3,0,-1): x[i]+=u[i]*x[i+1]
    x[-1]=x[-2]
    return x


def stationary(delta,points=20,R=1.4):
    """Nonlinear BVP for d in the forward stationary measure at r=1.
    Solve on a half-domain by odd symmetry. All forces have amplitude one.
    """
    n=max(18000,int(np.ceil(points*R/delta)))
    y=np.linspace(0.,R,n+1)
    h=y[1]
    t=y-EDGE
    g=np.zeros_like(y)
    phi=np.cosh(y)-1.
    idx=t>0
    g[idx]=-np.exp(-SMOOTH/t[idx])
    phi[idx]+=t[idx]*expn(2,SMOOTH/t[idx])
    F=-np.sinh(y)+g
    d=np.zeros_like(y)
    dp=d.copy()
    for trial in range(32):
        m=np.tanh(.5*(y+d))
        C=np.cosh(y+.5*d)*np.divide(np.sinh(.5*d),.5*d,
                   out=np.ones_like(y),where=np.abs(d)>1.e-7)
        a=F+delta*m*(1.-dp)
        new=tridiag(delta,h,a,C,g)
        change=np.max(np.abs(new-d))
        d=new
        dp=np.gradient(d,h,edge_order=2)
        # A few million elimination steps leave ~2e-12 absolute jitter in
        # the far tail on the finest grid. The edge has already converged.
        if change<max(1.e-12,2.e-18/h): break
    else: raise ArithmeticError("Stationary iteration failed")
    m=np.tanh(.5*(y+d))
    # Add a constant to the log weights for quadrature on the positive axis.
    logp=-phi/delta+cumulative_trapezoid(m,y,initial=0.)
    logp[[0,-1]]-=math.log(2.)
    omega=g*g+d*d+dp*dp
    with np.errstate(divide="ignore"):
        logq=logp+np.log(omega)
    lq=logsumexp(logq)
    cdf=np.cumsum(np.exp(logq-lq))
    cdf/=cdf[-1]
    # The shift is separate from log density normalization. No tiny
    # probability at the edge ever has to be exponentiated in isolation.
    return h,d,dp,cdf,lq-logsumexp(logp)


@njit(inline="always")
def fields(y,h,ds,prime):
    z=abs(y)/h
    i=int(z)
    if i>=len(ds)-1:
        return math.nan,math.nan,math.nan,math.nan,math.nan,math.nan
    r=z-i
    d=math.copysign(ds[i]*(1-r)+ds[i+1]*r,y)
    dp=prime[i]*(1-r)+prime[i+1]*r
    g=0.
    if abs(y)>EDGE:
        g=-math.copysign(math.exp(-SMOOTH/(abs(y)-EDGE)),y)
    F=-math.sinh(y)+g
    m=math.tanh(.5*(y+d))
    w=g*g+d*d+dp*dp
    return F,g,m,d,dp,w


@njit(inline="always")
def propagate(y,z,h,u,B):
    # Stable forms avoid subtracting nearly equal values of sinh.
    g0=0.
    g1=0.
    if abs(y)>EDGE: g0=-math.copysign(math.exp(-SMOOTH/(abs(y)-EDGE)),y)
    if abs(z)>EDGE: g1=-math.copysign(math.exp(-SMOOTH/(abs(z)-EDGE)),z)
    du=-g0-2.*math.cosh(y+.5*u)*math.sinh(.5*u)
    db=math.sinh(y)-math.cosh(y)*B-.5*g0*(1-B*B)
    up=u+h*du
    bp=B+h*db
    du1=-g1-2.*math.cosh(z+.5*up)*math.sinh(.5*up)
    db1=math.sinh(z)-math.cosh(z)*bp-.5*g1*(1-bp*bp)
    return u+.5*h*(du+du1),B+.5*h*(db+db1)


@njit(inline="always")
def error2(y,u,B,m,d,dp):
    t=math.tanh(.5*(u-d))
    a=math.tanh(.5*d)
    retro=(B+a)/(1.+B*a)
    D=t*(1.-m*m)/(1.+m*t)-dp*(retro-m)
    return D*D


@njit(inline="always")
def advance(y,s,dt,reverse,delta,h,ds,prime,F,m,dp):
    if reverse:
        q=.5*(1.-s*m)/(1.+s*m)
        flip=1.-math.exp(-dt*q)
        b=F+delta*(m+dp*(s-m))
    else:
        flip=.5*(1.-math.exp(-dt))
        b=F+delta*s
    sn=-s if np.random.random()<flip else s
    noise=math.sqrt(2.*delta*dt)*np.random.randn()
    yp=y+noise+dt*b
    f1,_,m1,_,dp1,_=fields(yp,h,ds,prime)
    if reverse:
        b1=f1+delta*(m1+dp1*(sn-m1))
    else:
        b1=f1+delta*sn
    yn=y+noise+.5*dt*(b+b1)
    return yn,sn


@njit(inline="always")
def dt_max(delta,y,frac,ceiling):
    x=max(0.,EDGE-abs(y))/(4.*delta)
    return min(ceiling,frac*delta*(1.+x*x))


@njit
def realization(delta,h,ds,prime,cdf,frac,ceiling,T,burn,times,ys,mass):
    # One stationary anchor drawn from P*omega, using reflection symmetry.
    i=np.searchsorted(cdf,np.random.random())
    y0=h*(i+np.random.random()-.5)
    F,g,m,d,dp,w=fields(y0,h,ds,prime)
    s0=1. if np.random.random()<.5*(1.+m) else -1.
    if not w>0: return math.nan,-1
    # Conditional backward history under the exact time-reversed drift/rates.
    y=y0
    s=s0
    times[0]=mass[0]=0.
    ys[0]=y
    n=0
    while times[n]<T+burn-1.e-12:
        if n+1>=len(times): return math.nan,-2
        dt=min(T+burn-times[n],dt_max(delta,y,frac,ceiling))
        yn,sn=advance(y,s,dt,True,delta,h,ds,prime,F,m,dp)
        if not math.isfinite(yn) or abs(yn)>=(len(ds)-1)*h: return math.nan,-3
        F,g,m,d,dp,wn=fields(yn,h,ds,prime)
        mass[n+1]=mass[n]+.5*dt*(w+wn)
        times[n+1]=times[n]+dt
        ys[n+1]=yn
        n+=1
        y,s,w=yn,sn,wn
    # Integrate the filters forwards to the anchor.
    u=0.
    B=0.
    for j in range(n,0,-1):
        u,B=propagate(ys[j],ys[j-1],times[j]-times[j-1],u,B)
    y=y0
    s=s0
    F,g,m,d,dp,w=fields(y,h,ds,prime)
    j=n
    while j>1 and times[j-1]>=T: j-=1
    denom=mass[j-1]+(T-times[j-1])/(times[j]-times[j-1])*(mass[j]-mass[j-1])
    value=error2(y,u,B,m,d,dp)/denom
    total=0.
    acc=0.
    t=0.
    # Along the future, every denominator contains the sampled anchor.
    while t<T-1.e-12:
        dt=min(T-t,dt_max(delta,y,frac,ceiling))
        yn,sn=advance(y,s,dt,False,delta,h,ds,prime,F,m,dp)
        if not math.isfinite(yn) or abs(yn)>=(len(ds)-1)*h: return math.nan,-4
        u,B=propagate(y,yn,dt,u,B)
        F,g,m,d,dp,wn=fields(yn,h,ds,prime)
        acc+=.5*dt*(w+wn)
        t+=dt
        past=max(0.,T-t)
        while j>1 and times[j-1]>=past: j-=1
        den=acc+mass[j-1]+(past-times[j-1])/(times[j]-times[j-1])*(mass[j]-mass[j-1])
        new=error2(yn,u,B,m,d,dp)/den
        total+=.5*dt*(value+new)
        value=new
        y,s,w=yn,sn,wn
    return total,n


@njit(parallel=True)
def ensemble(delta,h,ds,prime,cdf,frac,ceiling,T,burn,seed,count):
    out=np.empty((count,2))
    workers=4
    for j in prange(workers):
        capacity=int(150000+(T+burn)/ceiling)
        times=np.empty(capacity)
        ys=np.empty(capacity)
        mass=np.empty(capacity)
        for i in range(j,count,workers):
            np.random.seed(seed+i)
            x,n=realization(delta,h,ds,prime,cdf,frac,ceiling,T,burn,times,ys,mass)
            out[i,0]=x
            out[i,1]=n
    return out


def estimate(delta,idx,count,refined=False):
    """Return log rate, ratios and sampling uncertainty. The nonlinear-path
    estimate is computed before the comparison with the analytic asymptote.
    """
    points=32 if refined else 16
    R=max(1.4,min(3.,10*np.sqrt(delta)))+(.12 if refined else 0.)
    frac,ceiling,T,burn=(.018,.0025,12.,10.) if refined else (.05,.006,10.,8.)
    h,d,dp,cdf,lognorm=stationary(delta,points=points,R=R)
    seed=13700000+idx*50000
    tab=ensemble(delta,h,d,dp,cdf,frac,ceiling,T,burn,seed,count)
    if (tab[:,1]<0).any() or not np.isfinite(tab).all():
        raise ArithmeticError(("Non-finite path or path outside domain",idx,tab[tab[:,1]<0][:5]))
    x=tab[:,0]
    lograte=math.log(.25*delta)+lognorm+math.log(x.mean())
    se_log=x.std(ddof=1)/math.sqrt(count)/x.mean()
    # Independent diagnostic for Monte Carlo tails, including the largest
    # single sampled share of the estimated mean.
    top=x.max()/x.sum()
    f=math.sinh(EDGE)
    c=math.cosh(EDGE)
    xstar=math.sqrt(2*SMOOTH/f)
    leading=math.log(2./(f*f*(1+c))*math.sqrt(xstar/(2*f)))+2.25*math.log(delta)
    leading-=(c-1)/delta+2*math.sqrt(2*SMOOTH*f/delta)+SMOOTH*c/f
    ratio=math.exp(lograte-leading)
    return (delta,int(refined),R,h,frac,ceiling,T,burn,count,seed,lognorm,lograte,
            se_log,leading,ratio,se_log*ratio,-delta*lograte,top,int(tab[:,1].max()))


def run(full=False):
    print("Python",platform.python_version(),"NumPy",np.__version__,"Numba",numba.__version__)
    print("CPU workers",numba.get_num_threads(),"edge L=",EDGE,"b=",SMOOTH,"r=1, amplitude=1")
    print("Independent weighted stationary anchors. Natural logarithms.")
    base=[.12,.08,.06,.02,.01,.005,.002,.001,.0005,.0003,.0001,.00005,.000025,.00001]
    fine=[.12,.02,.001,.0001,.00001]
    if not full:
        base=[.12,.001,.0001]
        fine=[]
    count=12000 if full else 500
    print("    delta   refine   log(rate)  ratio to sharp limit  se(ratio)    -delta log(rate)     largest share")
    rows=[]
    for i,d in enumerate(base+fine):
        q=estimate(d,i,count,i>=len(base))
        rows.append(q)
        print(f"{d:10.6g} {q[1]:5d} {q[11]:14.7f} {q[14]:16.7f} {q[15]:12.5g} {q[16]:16.9g} {q[17]:13.4g}",flush=True)
    if full:
        print("Grid/time refinement: difference in units of combined sampling SE.")
        for j,d in enumerate(fine):
            a=rows[base.index(d)]
            b=rows[len(base)+j]
            print(d,(b[14]-a[14])/math.hypot(a[15],b[15]))
        np.savetxt(OUT/"weighted_edge.csv",rows,delimiter=",",fmt="%.14g",comments="",
           header="delta,refined,range,spatial_step,edge_dt_factor,max_dt,window,burn,independent_anchors,seed,log_mean_weight,log_rate,se_log_rate,log_sharp,ratio,se_ratio,minus_delta_log_rate,max_share,max_history_steps")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--all",action="store_true")
    run(p.parse_args().all)
