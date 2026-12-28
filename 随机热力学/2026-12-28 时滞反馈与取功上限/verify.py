"""Recreate all tables. Exact and interval tests run before numerical checks."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import json
import math
import sys

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.spatial import ConvexHull
from scipy.linalg import cholesky
from scipy.optimize import minimize_scalar
import mpmath as mp
import certify
import timing_bounds
import menu_bounds
from certify import csvwrite, HERE
from protocol import C, history, Optimal

RATE = np.array([1.,100.])
MASS = np.array([.8,.2])
T = 2.
S = np.log(100.)/99
DELAY = np.log(np.expm1(-200.)/np.expm1(-2.))/99
EARLY, LATE = .035, 1.05
BASE = history(RATE,MASS,[S],[0.,T],DELAY)
SEED = 20471228
COUNT = 1 << 19


def feedback(t):
    return history(RATE,MASS,[S],[0.,t,T],DELAY)


def timing_vector(t):
    """Coefficient in the independent coordinates (latest, old innovation)."""
    t = np.asarray(t)
    x,y = 1-C(t,RATE,MASS),1-C(T-t,RATE,MASS)
    v=BASE["H"].item()
    c=x+v/2-y
    root=np.sqrt(2*(2*x-c*c/v))
    latest=C(DELAY,RATE,MASS)-C(DELAY+t,RATE,MASS)
    past=C(DELAY+S,RATE,MASS)-C(DELAY+S+t,RATE,MASS)
    f=latest-c*BASE["K"][0,0]/v
    g=(past-BASE["O"].item()*latest)/np.sqrt(BASE["S"].item())
    return np.stack([f/root,g/root],axis=-1)


def menu(t):
    # Independent of the integer hull code. Integrate a squared linear function
    # on every normal cone, using its elementary trigonometric antiderivative.
    x=timing_vector(t)
    pts=np.vstack([x,-x])
    hull=ConvexHull(pts)
    p=pts[hull.vertices]
    e=np.roll(p,-1,axis=0)-p
    phi=np.unwrap(np.arctan2(-e[:,0],e[:,1]))
    a=np.r_[phi[-1]-2*np.pi,phi[:-1]]
    assert np.min(phi-a)>0
    u,v=p[:,0],p[:,1]
    i=(u*u+v*v)*(phi-a)/2+(u*u-v*v)*(np.sin(2*phi)-np.sin(2*a))/4
    i-=u*v*(np.cos(2*phi)-np.cos(2*a))/2
    return BASE["total"]+i.sum()/np.pi, len(p)//2


def two_choice(t_early,t_late):
    """Diagonalize the conditional work difference in standard normal variables."""
    def score(t):
        a=feedback(t)
        W=a["rule"]@cholesky(a["P"],lower=True)
        return (W.T@a["H"]@W)/2
    E,L=score(t_early),score(t_late)
    a,b=np.linalg.eigvalsh(E-L)
    assert a<0<b
    x=np.arctan(np.sqrt(-b/a))
    value=np.trace(L)+2/np.pi*((a+b)*x+(b-a)*np.sin(2*x)/2)
    assert abs(value-menu([t_early,t_late])[0])<1e-13
    return value


def phase_diagram(bound, hull):
    scale=bound["scale"]
    w=BASE["total"]
    first,second=bound["results"]
    opt=[minimize_scalar(lambda t:-feedback(t)[key],method="bounded",bounds=br,
                         options={"xatol":1e-14}) for key,br in [
                             ("recent",(.5,1.8)),("total",(.001,.2)),("total",(.5,1.8))]]
    for o,spec in zip(opt,[first,second]):
        assert o.success and spec["time"][0]<=o.x*scale<=spec["time"][1]
        assert spec["value"][0]<=-o.fun*scale<=spec["value"][1]
    rows=[]
    times=np.unique(np.r_[np.linspace(.0001,.15,160),np.linspace(.15,1.9999,301),
                          EARLY,LATE,S,[o.x for o in opt]])
    for t in times:
        a=feedback(t)
        f,g=timing_vector(t)
        assert abs(a["recent"]-w-f*f)<1e-12 and abs(a["gain"]-g*g)<1e-12
        rows.append(dict(t=t,recent=a["recent"],both=a["total"],gain=a["gain"],x=f,y=g))
    csvwrite("timing_curve",rows)
    nrows=[]
    for n in (4,8,16,32,64,128,256,512,1024,2048,4096,8192):
        for shape in ("uniform","graded"):
            t=np.arange(1,n+1)/(n+1)
            t=T*(t if shape=="uniform" else np.sin(np.pi*t/2)**2)
            val,size=menu(t)
            assert val<hull["global_value"][1]/scale
            nrows.append(dict(menu=shape,n=n,active=size,value=val))
    csvwrite("menus",nrows)
    # A plain angular sum measures the performance of a record-dependent time.
    t=np.linspace(.0001,T-.0001,12001)
    v=timing_vector(t)
    direction=np.arange(4096)*np.pi/4096
    z=np.vstack([np.cos(direction),np.sin(direction)])
    inds=np.concatenate([np.argmax(np.abs(v@b),axis=0) for b in np.split(z,64,axis=1)])
    value=w+2*np.mean(np.sum(v[inds]*z.T,axis=1)**2)
    assert abs(value-hull["global_value"][0]/scale)<1e-7
    csvwrite("directions",[dict(angle=u,choice=t[j]) for u,j in zip(direction,inds)])
    res=dict(sampled_value=value, two_preset=float(two_choice(EARLY,LATE)),
             paired_peak_times=float(two_choice(opt[1].x,opt[0].x)),
             second_peak_time=opt[2].x,second_peak_value=-opt[2].fun,
             same_time_relative=feedback(S)["gain"]/feedback(S)["recent"],
             reoptimized_relative=opt[1].fun/opt[0].fun-1)
    return res


def continuous(bound):
    gridrows,pathrows=[],[]
    rec=Optimal(RATE,MASS,[],DELAY,T)
    both=Optimal(RATE,MASS,[S],DELAY,T)
    gain=Optimal(RATE,MASS,[S],DELAY,T,previous_only=True)
    assert abs(rec.value+gain.value-both.value)<1e-13
    for t in np.linspace(0.,T,501):
        u,v=both.path(t)
        assert abs(u-rec.path(t).item())+abs(v-gain.path(t).item())<1e-13
        pathrows.append(dict(time=t,recent=u,old=v))
    csvwrite("levels",pathrows)
    summaries=[]
    for name,obj in zip(("recent","both","gain"),(rec,both,gain)):
        lo,hi=bound["continuous"][name]
        assert lo<=obj.value*bound["scale"]<=hi
        err=obj.max_error()
        assert err<1e-11
        mu=MASS@RATE
        integral=quad(lambda t: np.sum(obj.slope(t)**2),0.,T,epsabs=1e-13,epsrel=1e-13)[0]
        prev=-1
        for j in range(11):
            n=1<<j
            h=T/n
            val,m=obj.grid(np.linspace(0.,T,n+1))
            assert prev<=val+1e-12 and val<=obj.value+1e-12
            prev=val
            gap=obj.value-val
            leading=mu*h*h*integral/12
            ceiling=mu*h*h*integral/np.pi**2
            assert gap<=ceiling
            gridrows.append(dict(record=name,n=n,work=val,gap=gap,ceiling=ceiling,
                                 leading=leading,ratio=gap/leading))
        assert abs(gap/leading-1)<.003
        summaries.append(dict(record=name,value=obj.value,linear_residual=obj.error,condition=obj.condition,
                              integral_residual=err,energy=integral,coefficients=obj.coeff.tolist()))
    csvwrite("grids",gridrows)
    # Other dimensions and noisy records, including a single-mode exact check.
    tests=[]
    for m in range(1,8):
        rate=np.geomspace(.21,8,m)
        w=np.arange(1.,m+1)
        w/=w.sum()
        a=Optimal(rate,w,[.03,.53],.11,1.23,.07,.22)
        err=a.max_error()
        for n in (1,3,9,27):
            t=np.linspace(0.,1.23,n+1)**1.0
            ref=history(rate,w,[.03,.53],t,.11,.07,.22)
            val,_=a.grid(t)
            assert abs(val-ref["total"])<2e-12 and val<a.value
        assert err<1e-10
        tests.append(dict(modes=m,condition=a.condition,integral_residual=err,work=a.value))
    l=1.7
    single=Optimal([l],[1.],[],0.,T)
    assert abs(single.value-l*T/(2*(2+l*T)))<1e-12
    return dict(main=summaries,others=tests)


def sample():
    """Exact OU transitions and mechanical jump work, in independent batches.

    Each reset rule has its own future Brownian increments. The two candidate
    schedules share initial states and each path uses only its selected branch.
    """
    size=4096
    rng=np.random.default_rng(SEED)
    root=np.sqrt(MASS)
    early,late=feedback(EARLY),feedback(LATE)
    def propagate(X,t,u):
        decay=np.exp(-RATE*t)
        noise=np.sqrt(-np.expm1(-2*RATE*t))
        return decay*X+(1-decay)*root*u[:,None]+noise*rng.normal(size=X.shape)
    def work(X,t,u,v):
        w=u*(X@root)-u*u/2
        X=propagate(X,t,u)
        w+=(v-u)*(X@root)-(v*v-u*u)/2
        X=propagate(X,T-t,v)
        return w-v*(X@root)+v*v/2
    totals=[]
    for i in range(COUNT//size):
        zero=np.zeros(size)
        X=rng.normal(size=(size,len(MASS)))
        old=X@root
        X=propagate(X,S,zero)
        now=X@root
        X=propagate(X,DELAY,zero)
        pair=np.c_[now,old]
        choice=(np.abs(old-BASE["O"].item()*now)>np.sqrt(BASE["S"].item())*np.abs(now))
        a=early["rule"]@pair.T
        b=late["rule"]@pair.T
        qa=np.sum(a*(early["H"]@a),axis=0)
        qb=np.sum(b*(late["H"]@b),axis=0)
        we=work(X,EARLY,*a)
        wl=work(X,LATE,*b)
        wr=work(X,LATE,*(late["reduced"]*now))
        u=BASE["reduced"].item()*now
        ws=work(X,EARLY,u,u)
        totals.append(np.stack([ws,we,wl,wr,np.where(choice,we,wl),np.where(qa>qb,we,wl)],axis=1))
    names=["single","early_both","late_both","late_recent","magnitude","larger_value"]
    a,b,c,d=early["recent"],early["gain"],late["recent"],late["gain"]
    theory=[BASE["total"],a+b,c+d,c,(a+b+c+d)/2+(b-a+c-d)/np.pi,two_choice(EARLY,LATE)]
    totals=np.array(totals)
    rows=[]
    for i,name in enumerate(names):
        x=totals[:,:,i]
        mean=x.mean()
        se=x.std(ddof=1)/np.sqrt(COUNT)
        z=(mean-theory[i])/se
        assert abs(z)<5.
        rows.append(dict(protocol=name,seed=SEED,count=COUNT,batch=size,work=mean,stderr=se,
                         predicted=theory[i],standardized=z))
    csvwrite("paths",rows)
    # Retain sufficient statistics for each independent block.
    block=[]
    for j,t in enumerate(totals):
        block.append(dict(batch=j,**{x: t[:,i].sum() for i,x in enumerate(names)},
                          **{x+"_sq": t[:,i]@t[:,i] for i,x in enumerate(names)}))
    csvwrite("path_blocks",block)
    return max(abs(r["standardized"]) for r in rows)


def example():
    rate,mass=np.array([1.,2.]),np.array([.5,.5])
    T1=np.log(2.)
    d=np.log(1.5)
    times=[0,np.log(4/3),T1]
    data=[]
    for t in np.unique(np.r_[np.linspace(0.,1.6,341), d, d+T1, d+times[1]]):
        g=C(t+T1,rate,mass)-C(t,rate,mass)*C(T1,rate,mass)
        a=history(rate,mass,[T1],[0,T1],t)
        b=history(rate,mass,[T1],times,t)
        data.append(dict(t=t,signal=g,first=a["residual"].item(),one=a["gain"],two=b["gain"]))
    csvwrite("blind",data)
    lines=[]
    for r in [np.array([1.,2.]),np.array([1.,2.,5.]),np.array([1.,2.,5.,11.])]:
        p=np.ones(len(r))/len(r)
        from scipy.optimize import brentq
        for s in [.1,.35,.7,1.,2.,4.]:
            t=brentq(lambda d: history(r,p,[s],[0,T1],d)["residual"].item(),0.,5.)
            lines.append(dict(m=len(r),lag=s,delay=t))
    for m in [2,3,4]:
        vals=[row["delay"] for row in lines if row["m"]==m]
        assert max(abs(np.array(vals)-d))<1e-10 if m==2 else min(np.diff(vals))>1e-6
    csvwrite("lag",lines)


def parity():
    """Independent high-precision integral spectrum and discrete tests."""
    mp.mp.dps=72
    def c(t):
        return (mp.exp(-t)-mp.exp(-5*t))/(4*t) if t else mp.mpf(1)
    rows=[]
    for k in range(1,6):
        ages=[mp.mpf(j)/4 for j in range(1,k+1)]
        clocks=[mp.mpf(j)/5 for j in range(k+1)]
        def aug(d,ages=ages,times=clocks,noise=0):
            return mp.det(mp.matrix([[c(x)+noise*(i==0)]+[c(x+d+l)-c(x+d+r)
                                   for l,r in zip(times,times[1:])] for i,x in enumerate([0]+ages)]))
        at0=aug(0)
        raw=aug(0,noise=1)-at0
        assert raw>0 and at0*(-1)**k>0
        row=dict(k=k,threshold_magnitude=mp.nstr(abs(at0)/raw,28),delay="",derivative="",
                 min_lag_sensitivity="",max_clock_sensitivity="")
        if k%2:
            hi=mp.mpf(2)
            assert aug(hi)>0
            lo=mp.mpf(0)
            for _ in range(120):
                x=(lo+hi)/2
                if aug(x)>0:
                    hi=x
                else:
                    lo=x
            d=(lo+hi)/2
            # Symmetric perturbations, independent of the analytical sign proof.
            h=mp.mpf("1e-10")
            der=(aug(d+h)-aug(d-h))/(2*h)
            assert der>0
            def moved(s,j,h):
                a=list(s)
                a[j]+=h
                return a
            ds=[(aug(d,moved(ages,j,-h))-aug(d,moved(ages,j,h)))/(2*h*der) for j in range(k)]
            dt=[(aug(d,times=moved(clocks,j,-h))-aug(d,times=moved(clocks,j,h)))/(2*h*der)
                for j in range(k+1)]
            assert min(ds)>0 and max(dt)<0 and abs(sum(dt)+1)<mp.mpf("1e-16")
            row.update(delay=mp.nstr(d,28),derivative=mp.nstr(der,24),
                       min_lag_sensitivity=mp.nstr(min(ds),14),max_clock_sensitivity=mp.nstr(max(dt),14))
        rows.append(row)
    csvwrite("continuous_rates",rows)


def run():
    if not __debug__:
        raise RuntimeError("Assertions are needed for verification")
    certify.run()
    bounds=timing_bounds.run()
    hull=menu_bounds.enclose()
    phase=phase_diagram(bounds,hull)
    tests=continuous(bounds)
    z=sample()
    example()
    parity()
    report=dict(version=dict(python=sys.version.split()[0],numpy=np.__version__,
                             scipy=scipy.__version__,mpmath=mp.__version__),
                seed=SEED,paths=COUNT,largest_mc_deviation_in_stderr=z,delay=DELAY,
                lag=S,duration=T,rate=RATE.tolist(),mass=MASS.tolist(),
                continuous=tests, independent_timing=phase)
    (HERE/"numerical.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8",newline="\n")
    print("Numerical checks passed",z,phase,flush=True)


if __name__=="__main__":
    run()
