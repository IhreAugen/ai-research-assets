"""Deterministic checks of the hidden-clock expansion.

Generates the data and figures for the companion research draft.
NumPy, SciPy and Matplotlib, offline CPU only, four threads or fewer.
The phase-clock calculation integrates the wrapped Gaussian images.
The Brownian-clock calculation uses a separate Feynman-Kac semigroup.
"""
from __future__ import annotations
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS"):
    os.environ[key]="4"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
import sys
import json
from pathlib import Path
from functools import lru_cache
import numpy as np
from numpy import pi
import scipy
from scipy.stats import ncx2
from scipy.linalg import eigh_tridiagonal
from math import comb, gamma
from scipy.special import logsumexp, roots_legendre
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

OUT=Path(__file__).resolve().parent
LENGTH=2*pi/np.sqrt(3)
CHI=LENGTH**2/16
DRIFT=.85
GAMMA=.83
OMEGA=8.
DIFF=1.0
NAVY, TEAL, RUST, GOLD = "#153C67","#00817C","#AB3F37","#BE7514"
INK, MUTED = "#172737","#51677B"
mpl.rcParams.update({
    "font.family":"DejaVu Sans","font.size":7.7,"mathtext.fontset":"dejavusans",
    "axes.labelsize":7.9,"axes.spines.top":False,"axes.spines.right":False,
    "axes.linewidth":.65,"axes.edgecolor":MUTED,"axes.labelcolor":INK,
    "text.color":INK,"xtick.color":MUTED,"ytick.color":MUTED,
    "xtick.labelsize":6.7,"ytick.labelsize":6.7,"xtick.major.size":2.5,
    "ytick.major.size":2.5,"xtick.major.width":.55,"ytick.major.width":.55,
    "lines.linewidth":1.5,"lines.solid_capstyle":"round",
    "legend.frameon":False,"legend.fontsize":6.6,"pdf.fonttype":42,
    "savefig.facecolor":"white",
})


def save(fig,name):
    fig.savefig(OUT/(name+".pdf"),metadata={"CreationDate":None,"ModDate":None,
                "Creator":"verify_clock.py"})
    fig.savefig(OUT/(name+".png"),dpi=245)
    plt.close(fig)


@lru_cache(maxsize=None)
def gauss(n):
    return roots_legendre(n)


def partition(left,right,n,breaks=()):
    a=np.unique(np.clip([left,*breaks,right],left,right))
    x,w=gauss(n)
    stretch=np.diff(a)[:,None]/2
    y=(a[1:]+a[:-1])[:,None]/2+stretch*x
    return y.ravel(),(stretch*w).ravel()


def zgrid(limit,n,extra=()):
    r=min(limit,50.)
    return partition(-r,r,n,[-18,-7,-2,0,2,7,18,*extra])


def psi(x):
    # x-1+exp(-x) with the cancellation handled before stationary averaging.
    return np.where(abs(x)<1.e-3,
            x*x*(.5+x*(-1/6+x*(1/24+x*(-1/120+x/720)))),
            x+np.expm1(-x))


def fast_prefactor(b=DRIFT):
    a=b*LENGTH/2
    return 4*np.sqrt(pi)*(np.cosh(a)-1)/LENGTH


def mismatch_factor(b=DRIFT):
    a=b*LENGTH/2
    return (pi*pi+a*a)/8-(a/2)/np.tanh(a/2)


def effect_integral(b=DRIFT):
    # Independent check of the closed-form mismatch integral.
    a=b*LENGTH/2
    z,w=zgrid(48,72)
    x=z+a/2
    y=z-a/2
    weight=np.sinh(a)**2/(np.cosh(y)*np.cosh(x)**2)
    return w@(z*z*weight)/(2*pi*(np.cosh(a)-1))


def phase_clock(t,m,phi,omega=OMEGA):
    # Time average of 1-GAMMA*sin((phase+omega*s)/2)**(2m).
    # The phase phi here is the CENTER of the interval.
    h=comb(2*m,m)+np.zeros_like(phi)
    for k in range(1,m+1):
        h+=2*(-1)**k*comb(2*m,m-k)*np.cos(k*phi)*np.sinc(k*omega*t/(2*pi))
    return 1-GAMMA*h/(4**m)


def phase_ref(t,m):
    p=.5/m
    w=CHI*GAMMA/4**m
    return gamma(1+p)/pi*(t/w)**p


def wrapped_contrast(forward,reverse):
    """Image-axis loss, affinity correction and total density.

    The central image is the geometrically nearest one. Its affinity
    cancels when comparing the clock-resolved and angular-only ratios.
    """
    ix=forward.shape[-1]//2
    def relative(x):
        max_x=x[...,ix,None]
        z=x-max_x
        r=np.exp(z)
        r[...,ix]=0.
        return z,np.log1p(r.sum(axis=-1,keepdims=True)),max_x
    f,u,g=relative(forward)
    r,v,_=relative(reverse)
    value=psi((f-r)-(u-v))
    summed=np.exp(forward)*value
    return summed.sum(axis=-1), (u-v)[...,0], np.exp((g+u)[...,0])


def endpoint_pair(t,m,b=DRIFT,n=20,cut=3):
    """Exact Gaussian-image quadrature with and without the full clock.

    Divide both losses by sqrt(t) * exp(-CHI/t) before integrating.
    Resolve the smaller additional loss by a second likelihood ratio.
    """
    phase_scale=2*(t/(CHI*GAMMA))**(.5/m)
    phi,wp=partition(0.,pi,n,phase_scale*np.array([.5,1.25,2.5,5.,8.]))
    wp/=pi
    u=phase_clock(t,m,phi)
    assert min(u)>0 and max(u)<1.+5.e-15
    x=(CHI/t)*(1/u-1)
    tilt=wp*np.exp(-x)
    Z=np.sum(tilt)
    var_x=np.sum(tilt*(x-(tilt@x)/Z)**2)/Z
    z,w=partition(0,min(42.,LENGTH**2/(8*t)),n,[1.,3.,8.,16.,28.])
    j=np.arange(-cut,cut+1)
    out=np.zeros(3)
    for sign in (-1,1):
        delta=sign*(LENGTH/2-4*t*z/LENGTH)
        d=delta[:,None]+j*LENGTH
        c=(CHI-d*d/4)/t
        r=u[:,None,None]
        base=c[None,:,:]/r-x[:,None,None]-.5*np.log(r)-b*b*t*r/4
        f=base+b*d/2
        g=base-b*d/2
        full,aff,prob=wrapped_contrast(f,g)
        shared=logsumexp(base+np.log(wp[:,None,None]),axis=0)
        hidden,A,_=wrapped_contrast(shared+b*d/2,shared-b*d/2)
        extra=prob*psi(aff-A[None,:])
        out+=np.array([wp@(full@w),hidden@w,wp@(extra@w)])
    out*=4/LENGTH/np.sqrt(4*pi)
    full,hidden,gap=out
    chain_error=abs(full+gap-hidden)/full
    pred=fast_prefactor()*phase_ref(t,m)
    gap_ratio=(gap/full)/(t/CHI)**2
    return [m,t,full,hidden,gap,chain_error,Z,var_x,pred,
            gap_ratio,mismatch_factor()/(2*m),gap_ratio/(mismatch_factor()*var_x)]


def brownian_clock(t,m,n=384,diff=DIFF):
    """Compute the clock-tilt Laplace transform and its variance.

    The generator in the auxiliary angular coordinate is diff*d²/dy².
    Use midpoint-grid Neumann boundary conditions exploiting reflection.
    A symmetric tridiagonal eigensolve keeps only eigenvalues above -45.
    """
    h=pi/n
    y=h*(np.arange(n)+.5)
    v=(CHI*GAMMA/t)*np.sin(y/2)**(2*m)
    c=t*diff/h**2
    lap=-2*c*np.ones(n)
    lap[[0,-1]]=-c
    side=np.full(n-1,c)
    def fk(p):
        eig,vec=eigh_tridiagonal(lap-p*v,side,select='v',select_range=(-45.,2.))
        return float((vec.sum(axis=0)**2)@np.exp(eig)/n)
    step=.01
    z=np.array([fk(1+k*step) for k in range(-2,3)])
    variance=np.array([-1.,16.,-30.,16.,-1.])@np.log(z)/(12*step**2)
    if m==1:
        q=CHI*GAMMA/4
        xi=2*np.sqrt(q*diff)
        expected=np.sqrt(t/(2*pi))*(diff/q)**.25/np.sqrt(np.sinh(xi))
        var_lim=.25+xi/(8*np.tanh(xi))+xi**2/(8*np.sinh(xi)**2)
    else:
        expected=phase_ref(t,m)
        var_lim=.5/m
    return [m,t,z[2],expected,variance,var_lim]


def clock_nodes(alpha,limit,n,pitch=1.6):
    # x=R/s, with density proportional to x^(alpha-1).
    # At alpha=1/2 the x=0 endpoint is integrated in sqrt(x).
    cuts=np.arange(pitch,limit,pitch)
    if alpha==.5:
        r,w=partition(0.,np.sqrt(limit),n,np.sqrt(cuts))
        return r*r,2*w
    x,w=partition(0.,limit,n,cuts)
    return x,w*x**(alpha-1)


def posterior_channel(x,scale,n,ordinary_count=None):
    """Density-times-weights for the Brownian and limiting experiments.

    Ordinary Gaussian displacements enter through a noncentral chi-square
    statistic. Its conditional law is integrated directly. When no count
    is supplied, use the limiting unit-noise channel with slope 'scale'.
    """
    if ordinary_count is None:
        upper=12+scale*max(x)
        y,wy=partition(-12.,upper,n,np.arange(-10.,upper,3.))
        k=np.exp(-.5*(y[None,:]-scale*x[:,None])**2)/np.sqrt(2*pi)
        return k*wy
    k=ordinary_count
    if not k:
        return np.ones((len(x),1))
    t=CHI*scale
    u=(1/(1+scale*x))[:,None]
    p=np.sqrt(k/2)
    center=1+DRIFT**2*t/2
    cutoff=center*p
    upper=min(cutoff,12+p*(center-u.min()))
    y,wy=partition(-20.,upper,n,np.arange(-19.,upper,2.5))
    z=np.sqrt(2*k)*(cutoff-y[None,:])/u
    density=ncx2.pdf(z,k,k*DRIFT**2*t*u/2)*np.sqrt(2*k)/u
    return density*wy


def gamma_mmse(alpha,kappa,n=10,limit=38.):
    x,w=clock_nodes(alpha,limit,n)
    w*=np.exp(-x)/gamma(alpha)
    hist=posterior_channel(x,np.sqrt(kappa/2),n)
    p=w@hist
    q=(w*x)@hist
    r=(w*x*x)@hist
    mean=np.divide(q,p,out=np.zeros_like(q),where=p>0)
    return float(np.sum(r-q*mean))


def logdeficit(z):
    return np.where(abs(z)<1.e-3,
              z*z*(.5+z*(-1/3+z*(.25+z*(-.2+z/6)))),
              z-np.log1p(z))


def static_record(alpha,s,kappa,n=10,limit=38.,cut=3):
    """One marked wrapped increment and nobs-1 ordinary Gaussian increments.

    This is a matched asymptotic calculation. The actual wrapped-record
    correction differs by a term exponentially small at fixed nobs*s².
    """
    t=CHI*s
    nobs=max(1,int(round(kappa/s**2)))
    x,wx=clock_nodes(alpha,limit,n)
    # Frozen m=1 law. Common normalizing constants cancel in the ratio.
    assert alpha==.5 and s*limit<GAMMA/(1-GAMMA)
    wx=wx/((1+s*x)*np.sqrt(GAMMA-(1-GAMMA)*s*x))
    r=1+s*x[:,None,None]
    chan=posterior_channel(x,s,n,nobs-1)
    mass=max(abs(chan.sum(axis=1)-1))
    z,w=partition(0,min(32.,2/s),n,[.75,1.5,3.,6.,11.,19.])
    j=np.arange(-cut,cut+1)
    a=DRIFT*LENGTH/2
    first=0.
    correction=0.
    for sign in (-1,1):
        d=sign*(LENGTH/2-4*t*z/LENGTH)[:,None]+j*LENGTH
        base=(CHI-d[None,:,:]**2/4)*r/t-x[:,None,None]+.5*np.log(r)-DRIFT**2*t/(4*r)
        f=base+DRIFT*d/2
        g=base-DRIFT*d/2
        full,aff,prob=wrapped_contrast(f,g)
        first+=wx@(full@w)
        v=aff-aff[:1,:]
        p=prob*wx[:,None]
        m=p.T@chan
        centered=(p*np.expm1(-v)).T@chan
        moment=(p*psi(v)).T@chan
        ratio=np.divide(centered,m,out=np.zeros_like(centered),where=m>1.e-270)
        correction+=w@((moment-m*logdeficit(ratio)).sum(axis=1))
    report=correction/(s*s*first*mismatch_factor())
    return [alpha,s,nobs,nobs*s*s,float(report),gamma_mmse(alpha,nobs*s*s,n),float(mass)]


def even_prior(m,p):
    return gamma((2*p+1)/(2*m))/gamma(1/(2*m))


def even_coefficient(p,j):
    # binomial(2p,2j) (2j-1)!! 2^j
    from math import factorial
    return comb(2*p,2*j)*factorial(2*j)/factorial(j)


def window_stats(m,x):
    """Variance and covariance with X of a one-sided time-averaged signal.

    x=d*h. The actual recorder adds independent variance 2/h.
    Moments use V0 density proportional to exp(-v^(2m)).
    """
    from math import factorial
    mean,cross,twice=0.,0.,0.
    for j in range(m+1):
        a=even_coefficient(m,j)*x**j
        mean+=a*even_prior(m,m-j)/(j+1)
        cross+=a*even_prior(m,2*m-j)/(j+1)
        for k in range(2*m-j+1):
            b=even_coefficient(2*m-j,k)*x**k
            simplex=factorial(j)*factorial(k)/factorial(j+k+2)
            twice+=2*a*b*even_prior(m,2*m-j-k)*simplex
    var=twice-mean**2
    cov=cross-even_prior(m,m)*mean
    if m==1:
        assert np.allclose(var,.5+4/3*x+4/3*x*x,rtol=1.e-10)
        assert np.allclose(cov,.5)
    return var,cov


def plot_windows():
    fig,(p,q)=panel_pair()
    small=np.geomspace(1.e-10,.02,63)
    large=np.geomspace(1.,1.e11,75)
    allrows=[]
    for m,col in [(1,NAVY),(2,TEAL),(3,RUST)]:
        alpha=.5/m
        def fractions(d,h):
            var,cov=window_stats(m,d*h)
            noise=2/h
            gain=(cov**2/(var+noise))/alpha
            return gain,1.-gain
        short=np.array([fractions(d,d**(-.5)) for d in small])
        fast=np.array([fractions(d,d**(-2*m/(2*m+1))) for d in large])
        p.loglog(small,short[:,1],lw=1.4,color=col,label=fr"$m={m}$")
        q.loglog(large,fast[:,0],lw=1.4,color=col,label=fr"$m={m}$")
        allrows.append(dict(m=m,small_d=small.tolist(),upper_risk_fraction=short[:,1].tolist(),
                  large_d=large.tolist(),lower_gain_fraction=fast[:,0].tolist()))
    r=np.geomspace(3.e-8,6.e-5,6)
    p.loglog(r,.85*np.sqrt(r),ls=(0,(3,2)),lw=1.1,color=INK)
    p.text(3.e-6,.00046,r"$d^{1/2}$",fontsize=7)
    p.set(ylim=(.000035,1.6),xlim=(5.e-11,.04),xticks=[1.e-10,1.e-8,1.e-6,1.e-4,.01],
          yticks=[.0001,.001,.01,.1,1.],ylabel="Risk fraction")
    q.set(ylim=(2.e-9,.22),xlim=(.45,2.e11),xticks=[1.,1.e3,1.e6,1.e9],
          yticks=[1.e-8,1.e-6,1.e-4,.01],ylabel="Gain fraction")
    for xx,yy,lab,col in [(7.e7,1.9e-8,"2/3",NAVY),(9.e8,6.7e-7,"2/5",TEAL),
                        (2.0e8,.00027,"2/7",RUST)]:
        q.text(xx,yy,r"$d^{-"+lab+"}$",color=col,fontsize=7)
    for ax in (p,q):
        ax.set_xlabel(r"Rescaled diffusivity  $d$")
        ax.minorticks_off()
    p.legend(loc="upper left",fontsize=6.4,handlelength=1.7,labelspacing=.32)
    q.legend(loc="lower left",fontsize=6.4,handlelength=1.7,labelspacing=.25)
    save(fig,"windows")
    return allrows


def mixed_posterior_gap(p,q,v,weights,v2=None):
    """Integrate the conditional gap over a two-dimensional observation.

    p and q include observation quadrature weights. v and v2 are the
    common-affinity-subtracted log ratios. Setting v2 to None marks only
    the first observation in the posterior functional.
    """
    def pair(x,y):
        return (x*weights[:,None]).T@y
    m=pair(p,q)
    a=p*np.expm1(-v)
    first=pair(a,q)
    second=pair(p*psi(v),q)
    if v2 is not None:
        b=q*np.expm1(-v2)
        cross=pair(a,b)
        first+=pair(p,b)+cross
        second+=pair(p,q*psi(v2))+cross
    score=np.divide(first,m,out=np.zeros_like(m),where=m>1.e-270)
    return float(np.sum(second-m*logdeficit(score)))


def exact_two(t,n=17):
    """Full three-position law for a static m=1 environment.

    This checks the approximation based on one marked wrapped interval
    by an independent integral that retains BOTH wrapped intervals.
    """
    phi,w=partition(0.,pi,n,[.3,.8,1.4,2.1,2.8])
    w/=pi
    u=1.-GAMMA*np.sin(phi/2)**2
    r=1./u[:,None,None]
    zmax=2*CHI/t
    z,wz=partition(0,zmax,n,[1.,3.,6.,12.,22.,38.,.35*zmax,.75*zmax])
    delta=np.r_[LENGTH/2-4*t*z/LENGTH,-LENGTH/2+4*t*z/LENGTH]
    wz=np.r_[wz,wz]*4*np.sqrt(t)/(LENGTH*np.sqrt(4*pi))
    d=delta[:,None]+np.arange(-3,4)*LENGTH
    base=(CHI-r*d[None,:,:]**2/4)/t+.5*np.log(r)-DRIFT**2*t/(4*r)
    full,aff,density=wrapped_contrast(base+DRIFT*d/2,base-DRIFT*d/2)
    p=density*wz
    q=p*np.exp(-CHI/t)
    mass=max(abs(q.sum(axis=1)-1))
    v=aff-aff[:1,:]
    jc=w@(full@wz)
    gap=.5*mixed_posterior_gap(p,q,v,w,v)
    marked=mixed_posterior_gap(p,q,v,w)
    normal,dn=partition(-13.,13.,2*n,[-8.,-4.,-2.,0.,2.,4.,8.])
    scale=np.sqrt(2*pi*u[:,None])
    y=(normal[None,:]-np.sqrt(t/2)*DRIFT*u[:,None])/np.sqrt(u[:,None])
    q0=dn[None,:]*np.exp(-y*y/2)/scale
    unwrapped=mixed_posterior_gap(p,q0,v,w)
    den=jc*(t/CHI)**2*mismatch_factor()
    return [t,gap/den,marked/den,unwrapped/den,abs(unwrapped-gap)/gap,mass]


def panel_pair():
    fig,axes=plt.subplots(1,2,figsize=(6.92,2.07))
    fig.subplots_adjust(left=.086,right=.977,bottom=.223,top=.921,wspace=.355)
    for ax,letter in zip(axes,["(a)","(b)"]):
        ax.grid(axis="y",linewidth=.5,color="#E2E9EE")
        ax.set_axisbelow(True)
        ax.text(-.184,1.01,letter,transform=ax.transAxes,fontweight="bold")
    return fig,axes



def plot_phase():
    fig,(p,q)=panel_pair()
    times=np.geomspace(.0001,.065,18)
    dense=np.geomspace(times[0],times[-1],100)
    models=[]
    for m,c,marker in [(1,NAVY,"o"),(2,TEAL,"s"),(3,RUST,"^")]:
        vals=np.array([endpoint_pair(t,m,n=21) for t in times])
        assert np.max(vals[:,5])<2.e-12
        models+=vals.tolist()
        style=dict(color=c,marker=marker,ms=3,mfc="white",mew=.8,ls="none")
        p.loglog(dense,fast_prefactor()*phase_ref(dense,m),color=c,lw=1.2)
        p.loglog(times,vals[:,3],label=fr"$m={m}$",**style)
        q.semilogx(times,vals[:,9]/mismatch_factor(),lw=.9,color=c)
        q.semilogx(times,vals[:,9]/mismatch_factor(),**style)
        q.axhline(.5/m,color=c,lw=.85,ls=(0,(3,3)))
    for ax in [p,q]:
        ax.set(xlim=(.000075,.08),xlabel="Sampling interval  $t$",
           xticks=[1.e-4,.001,.01,.05])
        ax.minorticks_off()
        ax.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    p.set(ylabel=r"$J_1\,\exp(\chi/t)/\sqrt{t}$",ylim=(.014,1.6),yticks=[.02,.1,.5,1])
    p.yaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    q.set(ylabel=r"Scaled extra loss  $B_1$",ylim=(.118,.56),
          yticks=[1/6,.25,.375,.5],yticklabels=["1/6","1/4","3/8","1/2"])
    p.legend(loc="lower right",borderaxespad=.2,handlelength=1.,labelspacing=.3)
    save(fig,"mobility")
    return models


def plot_records():
    fig,(p,q)=panel_pair()
    grid=np.geomspace(.02,48.,61)
    limit=np.array([gamma_mmse(.5,k,n=14) for k in grid])
    p.semilogx(grid,limit,color=NAVY,lw=1.4,label="Frozen limit")
    p.axhline(.5,color=TEAL,lw=1.2,ls=(0,(3,3)),label=r"Slow diffusion after $t\to 0$")
    records=[]
    for s,marker,color in [(.025,"s",RUST),(.01,"o",GOLD)]:
        raw=np.array([static_record(.5,s,k,n=12) for k in np.geomspace(.02,48.,12)])
        records+=raw.tolist()
        p.plot(raw[:,3],raw[:,4],color=color,ls="none",marker=marker,
               mfc="white",mew=.82,ms=3.4,label=fr"$s={s:g}$")
    p.set(xlim=(.014,65.),ylim=(0.,.553),xticks=[.02,.1,1.,10.,50.],
          xlabel=r"Record length  $n(t/\chi)^2$",ylabel="Scaled extra loss  $B_n$",
          yticks=[0.,.1,.2,.3,.4,.5])
    p.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    p.legend(loc="lower left",fontsize=6.,labelspacing=.18,handlelength=1.35)
    p.minorticks_off()
    diff=np.geomspace(.05,40.,70)
    xi=np.sqrt(diff*CHI*GAMMA)
    v=.25+xi/(8*np.tanh(xi))+(xi/np.sinh(xi))**2/8
    q.semilogx(diff,v,color=TEAL,label="Diffusing limit")
    fk=[]
    for t,marker,c in [(.01,"s",RUST),(.001,"o",GOLD)]:
        dgrid=np.geomspace(.05,40.,12)
        tests=[brownian_clock(t,1,n=1024,diff=d) for d in dgrid]
        fk+=[[d,*r] for d,r in zip(dgrid,tests)]
        q.plot(dgrid,np.array(tests)[:,4],ls="none",marker=marker,ms=3.4,
               mew=.82,color=c,mfc="white",label=fr"$t={t:g}$")
    q.set(xlim=(.038,51.),xticks=[.05,.2,1.,5.,20.],ylim=(.46,.96),
          yticks=[.5,.6,.7,.8,.9],xlabel=r"Environmental diffusivity  $D$",
          ylabel=r"Tilted variance")
    q.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    q.minorticks_off()
    q.legend(loc="upper left",fontsize=6.2,handlelength=1.5,labelspacing=.28)
    save(fig,"memory")
    return records,fk,np.column_stack((grid,limit)).tolist()


def main():
    data=dict(python=sys.version.split()[0],numpy=np.__version__,scipy=scipy.__version__,
        matplotlib=mpl.__version__,threads=4,L=LENGTH,drift=DRIFT,chi=CHI,
        gamma=GAMMA,omega=OMEGA,constant=mismatch_factor())
    data["closed_integral_checks"]=[[b,effect_integral(b),mismatch_factor(b)]
                                  for b in (.1,.4,.85,1.2,2.)]
    assert max(abs(x-y) for b,x,y in data["closed_integral_checks"])<1.e-10
    data["phase_columns"]=["m","t","clock_scaled","angular_scaled","extra_scaled",
        "chain_relative","Z","tilted_var","loss_leading","gap_s2","gap_s2_limit",
        "gap_over_Ks2var"]
    data["phase"]=plot_phase()
    data["linear_windows"]=plot_windows()
    data["three_position_columns"]=["t","exact_scaled","one_mark_scaled",
             "one_mark_unwrapped_scaled","relative_error","mass_error"]
    data["three_positions"]=[exact_two(t) for t in (.015,.025,.04,.065,.1,.14,.2)]
    refinements=[]
    for j in (1,3,5):
        a=data["three_positions"][j]
        b=exact_two(a[0],n=22)
        refinements.append([a[0],max(abs(a[k]-b[k]) for k in (1,2,3))])
    assert max(d[-1] for d in refinements)<1.e-8
    assert max(d[-1] for d in data["three_positions"])<1.e-8
    data["three_position_refinement"]=refinements
    data["frozen_columns"]=["alpha","s","n","n_s2","estimate","limit","channel_mass_error"]
    data["brownian_columns"]=["D","m","t","proxy_Z","Z_leading","proxy_variance","limit"]
    data["frozen"],data["brownian"],data["gamma_channel"]=plot_records()
    data["phase_refinement"]=[]
    for t,m in [(.0001,1),(.001,2),(.015,3),(.065,2)]:
        d=np.array(endpoint_pair(t,m,n=21))
        e=np.array(endpoint_pair(t,m,n=30,cut=4))
        err=float(np.max(abs(d[2:5]/e[2:5]-1)))
        data["phase_refinement"].append([t,m,err])
        assert err<5.e-7
    data["frozen_refinement"]=[]
    for s,k in [(.025,.02),(.025,4.),(.01,1.),(.01,40.)]:
        a=static_record(.5,s,k,n=12)
        b=static_record(.5,s,k,n=17,limit=44.,cut=4)
        data["frozen_refinement"].append([s,k,abs(a[4]-b[4]),abs(a[5]-b[5])])
        assert max(abs(a[j]-b[j]) for j in (4,5))<.0003
    data["brownian_refinement"]=[]
    for t,d in [(.001,.05),(.001,1.),(.01,40.)]:
        a=brownian_clock(t,1,n=1024,diff=d)
        b=brownian_clock(t,1,n=2048,diff=d)
        data["brownian_refinement"].append([t,d,abs(a[4]-b[4])])
        assert abs(a[4]-b[4])<.002
    (OUT/"clock_checks.json").write_text(json.dumps(data,indent=2,allow_nan=False)+"\n",
                                          encoding="utf-8")
    print("K =",mismatch_factor()," phase =",data["phase_refinement"])
    print("Frozen =",data["frozen_refinement"])
    print("Brownian =",data["brownian_refinement"])


if __name__=="__main__":
    main()
