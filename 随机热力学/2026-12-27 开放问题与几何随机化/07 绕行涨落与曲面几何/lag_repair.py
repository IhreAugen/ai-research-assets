"""Two-sided identification at a fixed sampling interval from integrated windings.

A 'trace' lag is Cov(|U0|^2/d, |Uk|^2/d), a 'shape' lag is E tr(Z0 Zk).
Inputs here are finite Galerkin predictions, NOT independent trajectory data.
The functions in the first section work without any spectral data. For the
infinite-lag sum, see the truncation correction or use exact population data.
"""
from math import pi
import csv
import numpy as np
from bolza_moments import HERE, data, spectral, filterval
from bolza import build

def repair(lags,n):
    """Return a lower bound on one unobserved same-block bracket variance."""
    if len(lags)<n+1:raise ValueError("need n+1 disjoint lags")
    a=np.array(lags[:n+1],dtype=np.longdouble)
    out=np.longdouble(0)
    for j in range(n+1):
        out+=(2*a[0])/(j+2)
        a=a[:-1]-a[1:]
    return float(out)

def estimates(d,dt,shape,trace,fourth,n,sumlags=None,gap=None):
    """Population bracket. For empirical data add the statistical penalty.
    If sumlags is supplied use it exactly and omit gap. Otherwise use all m
    supplied shape lags for the partial sum, with a spectral gap lower bound.
    """
    if dt<=0 or int(d)!=d or d<2 or n<0:raise ValueError("dimensions")
    c=d*(d+2)/2
    f=fourth/2-c*dt**2
    if sumlags is None:
        if gap is None or gap<=0:raise ValueError("need gap or sumlags")
        s=sum(shape)
        tail=shape[-1]*np.exp(-dt*gap)/(-np.expm1(-dt*gap))
    else:s,tail=sumlags,0.
    lo,hi=repair(shape,n),f-c*repair(trace,n)
    return pi/dt*(s+lo/2),pi/dt*(s+tail+hi/2)

def error_cost(n):
    return sum(2.**(j+1)/(j+2) for j in range(n+1))

def prediction(spec,dt,n):
    a,w=spec
    v=-np.expm1(-a*dt)
    ww=w*(v/a)**2
    lags=np.array([np.dot(ww,np.exp(-k*a*dt)) for k in range(n+1)])
    total=np.dot(w,v/a**2)
    diag=dt**2*np.dot(w,filterval(a*dt)/3)
    same=np.array([2*np.dot(ww,v**j)/(j+2) for j in range(n+1)]).cumsum()
    return lags,total,diag,same

def run(fine=False):
    if fine:
        systems=[build(112,144,k) for k in (0,1)]
        orders=[80,112]
    else:
        systems=data()
        orders=[32,64]
    out=HERE/('repair_fine.csv' if fine else 'repair.csv')
    n=12
    with out.open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f)
        w.writerow('L shift delta n lo hi width projected analytic_bias_upper analytic_bias_lower error_amplification direct_minus_recurrence'.split())
        for L in orders:
            for shift in [0.,.02,.04]:
                a,bb=spectral(systems[1],shift,L,1)
                y=(a,12*bb)
                t=spectral(systems[0],shift,L,0)
                phi=pi*np.dot(y[1],1/a)
                for dt in [.0003,.001,.002,.005,.01,.02,.05,.1]:
                    s,stot,sd,ss=prediction(y,dt,n)
                    b,_,bd,bs=prediction(t,dt,n)
                    fourth=24*(dt**2+bd)+2*sd
                    assert abs(pi/dt*(stot+.5*sd)-phi)<2.e-11
                    last=1.e50
                    for j in range(n+1):
                        l,h=estimates(4,dt,s,b,fourth,j,sumlags=stot)
                        upper=pi/(2*dt)*12*(bd-bs[j])
                        lower=pi/(2*dt)*(sd-ss[j])
                        err=max(abs(phi-l-lower),abs(h-phi-upper))
                        assert err < 4.e-11 and l-3.e-11<=phi<=h+3.e-11
                        assert h-l <= last+1.e-10
                        last=h-l
                        # A population bracketing interval with independent tail control.
                        lf,hf=estimates(4,dt,s,b,fourth,j,gap=min(a))
                        assert lf<=phi+3e-11 and hf>=phi-3e-11
                        w.writerow([L,shift,dt,j,l,h,h-l,phi,upper,lower,error_cost(j),err])
                        if dt in (.001,.02) and j in (0,1,3,8) and shift==.04 and L==orders[-1]:
                            print(f"L={L}, dt={dt}, n={j:2d}: [{l:.10f},{h:.10f}], width={h-l:.3g}, err={err:.3g}")
    print("PASS. Population test for projected spectrum only. Output:",out.name)

if __name__=="__main__":
    import sys
    run('--fine' in sys.argv)
