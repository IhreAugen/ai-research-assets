"""Bounds with the original clock and the evidence alone. Two distinct methods."""
import os
from pathlib import Path
import numpy as np
from flint import arb,ctx
from modes import modes,down,up,as_ball
from grid import table
from build import load
ctx.prec=160
kernel_rows=[]

def kernel(dt,h,n):
    # Hyperbolic hats interpolate the Bayesian value as a function of prior.
    sigma=(2*dt).sqrt()
    den=2*(4*h).sinh()
    def half(a):
        v=arb(0)
        for k in (4,-4):
            shift=k*dt
            d=((a+h+shift)/sigma).erf()-((a+shift)/sigma).erf()
            v+=(k*(a+h)).exp()*d*(k//4)
        return v/(2*den)
    vals=[]
    for k in range(2*n+1):
        u=h*k
        if k>1 and u-h>10*dt.sqrt():
            break
        z=half(u)+half(-u)
        vals.append(max(down(z),0.) if z>0 else 0.)
    f=np.array(vals)
    assert 0<f[0] and f.min()>=0 and f[0]+2*sum(f[1:])<=1.+1.e-12
    return f

def scalar(lam):
    l,r=arb(0),arb(6)
    for i in range(96):
        m=(l+r)/2
        if m+m.sinh()>16*lam:
            r=m
        else:
            l=m
    assert l+l.sinh()<16*lam<r+r.sinh()
    a=l.union(r)
    return a,a*(a/2).tanh()/32+lam/(1+a.exp())

def time_grid(n,m,L):
    spec=modes(160)
    h=arb(5)/(8*n)
    lam=arb(L)/1000
    root,t0=scalar(lam)
    times=[arb(0)]+[arb(2)**i for i in range(-15,-1)]
    pieces=[];running=[arb(0)]
    for i,(l,r) in enumerate(zip(times,times[1:])):
        dt=(r-l)/m
        k=kernel(dt,h,n)
        pieces.append(k)
        c=[w/b*(-b*l).exp() for b,w in spec]
        rho=[(-b*dt).exp() for b,w in spec]
        inc=[1-v for v in rho]
        for j in range(m):
            running.append(dt+sum(a*b for a,b in zip(c,inc)))
            c=[a*b for a,b in zip(c,rho)]
        mass=as_ball(k[0])+2*sum(as_ball(v) for v in k[1:])
        assert mass<=(-8*dt).exp()
        kernel_rows.append(dict(n=n,m=m,L=L,block=i,dt=f"{float(dt):.13g}",
                                last=len(k)-1,retained=f"{float(mass):.13f}",
                                exact=f"{float((-8*dt).exp()):.13f}"))
    assert abs(sum(running)-times[-1]-sum(w/b*(1-(-b*times[-1]).exp())
               for b,w in spec))<arb("1e-28")
    grid=[i*h for i in range(n+1)]
    obs=np.array([down(lam/2*(-4*x).exp()) for x in grid])
    g=np.array([down((4*x).cosh()) for x in grid])
    pay=np.array([down(v) if i else 0. for i,v in enumerate(running)])
    def terminal(x):
        q=lam/2*(-4*x).exp()
        if 8*x>root:
            return down(q)
        assert 8*x<root
        return min(down(q),down((4*x).cosh()*(t0+running[-1])-x*(4*x).sinh()/4))
    a=np.array([terminal(x) for x in grid])
    b=np.zeros_like(a)
    assert a.min()>0 and pay.min()>=0 and m%2==0
    for j in range(len(pieces)-1,-1,-1):
        k=pieces[j]
        load().lower(n,len(k)-1,m,pay[j*m:(j+1)*m],k,g,obs,a,b)
        assert np.all((a<=obs)&(a>=0))
    # Relative gamma for at most (4n+10) elementary operations per layer.
    assert 14*m*(4*n+10)*2.**-53<2.e-8
    return float(a[0])-L/5000-4.e-8

def skeleton(n):
    # The t_j are exits of the observed displacement from bands of halfwidth h.
    # At the j-th exit, signs and holding times are independent. Bound the
    # decreasing continuation fees from above by a left-endpoint step function.
    h=arb(5)/(8*n)
    steps=2*n*n
    ends=[];i=0
    while i<steps:
        i=min(steps,i+max(1,i//2000))
        ends.append(i)
    base=h*(4*h).tanh()/4
    rs=[((4*h).cosh()/(h*(16+2*b).sqrt()).cosh(),w/b) for b,w in modes(160)]
    c=np.array([up(w*(1-r)) for r,w in rs])
    rho=np.array([up(r) for r,w in rs])
    assert np.all((rho<1)&(rho>0)) and np.all(c>0)
    v=c.copy()
    # At most steps products per term, with nonnegative terms only.
    # Add 4e-10 relatively after rounding the input coefficients upwards.
    pay=[]
    prev=0
    assert steps<600000
    for end in ends:
        pay.append((float(v.sum())+up(base))*(1+4.e-10))
        for _ in range(prev,end):
            v*=rho
        prev=end
    g=np.array([up((4*i*h).cosh()) for i in range(n+1)])
    q=np.array([up((-4*i*h).exp()/2) for i in range(n+1)])
    p=up(1/(2*(4*h).cosh()))
    return steps,np.array(ends,dtype=np.int32),np.array(pay),g,q,p

def restricted(n,pars,L):
    steps,ends,pay,g,q,p=pars
    obs=q*(L/1000)*(1+1.e-14)
    a=obs.copy()
    b=obs.copy()
    load().upper(n,steps,len(ends),ends,pay,g,obs,p,a,b)
    assert np.isfinite(a).all() and a.min()>0 and steps%2==0
    return a[0]-L/5000+3.e-9

def main():
    from math import floor,ceil
    lower=[]
    for n,m,ls in [(1024,64,[1285]),(4096,256,[1270,1285,1305])]:
        for L in ls:
            v=time_grid(n,m,L)
            print("delayed fees",n,L,v,flush=True)
            lower.append(dict(n=n,m=m,L=L,lb_nano=floor(v*1.e9)))
    upper=[];fees=[]
    for n in (448,):
        p=skeleton(n)
        left=0
        for r,(e,c) in enumerate(zip(p[1],p[2])):
            fees.append(dict(n=n,block=r,start=left,end=e,pay=f"{c:.16g}"))
            left=e
        for L in range(1260,1311,2):
            v=restricted(n,p,L)
            upper.append(dict(n=n,L=L,ub_nano=ceil(v*1.e9)))
    table("lower.csv",lower)
    table("hats.csv",kernel_rows)
    table("upper.csv",upper)
    table("fees.csv",fees)
    print(len(upper),"exit lattices verified",flush=True)

if __name__=="__main__":
    if "MOVIE_KERNELS" in os.environ:
        main()
    else:
        from build import run_one
        run_one("untimed.py")
