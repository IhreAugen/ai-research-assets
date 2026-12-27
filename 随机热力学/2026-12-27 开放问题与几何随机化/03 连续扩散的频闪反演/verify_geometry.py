"""Deterministic CPU checks for the short-time sampling paper.

Requires NumPy, SciPy and Matplotlib. No GPU, experiment data or network.
All normalized losses are formed before numerical quadrature to resolve
effects that would vanish on subtracting two nearly equal entropies.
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
from scipy.optimize import brentq
from scipy.special import logsumexp, roots_legendre
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

OUT=Path(__file__).resolve().parent
LCRIT=pi/np.sqrt(3)
U=.85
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
                "Creator":"verify_geometry.py"})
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


def two_profile(z,a):
    # r_+=log((1+exp(2*z+2*a))/(1+exp(2*z))); reflect for r_-.
    y_plus=psi(np.log1p(np.expm1(2*a)/(1+np.exp(-2*z))))
    y_minus=psi(np.log1p(np.expm1(-2*a)/(1+np.exp(2*z))))
    return y_plus,y_minus


def profile_integral(a,p=1,n=60):
    z,w=zgrid(50,n)
    p1,p2=two_profile(z,a)
    return float(np.dot(w,np.exp(-z)*p1**p+np.exp(z)*p2**p))


def profile_formula(a,p=1):
    if p==1:
        return 2*pi*(np.cosh(a)-1)
    if p!=2:
        raise ValueError("p must be 1 or 2")
    return 2*pi*(np.cosh(a)*np.sinh(a)**2-
                 4*(np.cosh(a)+1)*np.log(np.cosh(a/2)))


def score_moments(log_forward,log_reverse):
    """Last axis enumerates branches. Returns sums of F * psi(r)^p, p=1,2.

    Remove the dominant branch affinity before using log1p. This is needed
    since near the edges of the integration domain the two sums are huge
    relative to the actual information loss.
    """
    ix=np.argmax(log_forward,axis=-1,keepdims=True)
    def rel(logs):
        x=logs-np.take_along_axis(logs,ix,axis=-1)
        weights=np.exp(x)
        np.put_along_axis(weights,ix,0.,axis=-1)
        return x,np.log1p(weights.sum(axis=-1,keepdims=True))
    f,u=rel(log_forward)
    r,v=rel(log_reverse)
    error=psi((f-r)-(u-v))
    w=np.exp(log_forward)*error
    return w.sum(axis=-1),(w*error).sum(axis=-1)


def ring_scaled(t,length,u=U,n=42,cut=3):
    """Moment integrals for lifted residual, divided by sqrt(t)*exp(-L²/16t)."""
    z,w=zgrid(length**2/(8*t),n)
    s=length/2+(4*t/length)*z
    d=s[:,None]+length*np.arange(-cut,cut+1)
    log_base=(length**2/16-d*d/4)/t-u*u*t/4
    a,b=score_moments(log_base+u*d/2,log_base-u*d/2)
    factor=4/length/np.sqrt(4*pi)
    return float(factor*(w@a)),float(factor*(w@b))


def sphere_amp(theta,t):
    # S^3 kernel = exp(-theta²/4t) (4*pi*t)^(-3/2) exp(sphere_amp).
    # Pair the central and -1 images explicitly near pi. Remaining images
    # are exponentially negligible in the tested time range.
    r=theta+ (theta-2*pi)*np.exp(-pi*(pi-theta)/t)
    close=theta>pi-.1
    r=np.where(close,2*(theta-pi)+(theta-2*pi)*np.expm1(-pi*(pi-theta)/t),r)
    for k in (1,-2,2):
        a=theta+2*pi*k
        r+=a*np.exp(-(a*a-theta*theta)/(4*t))
    return t+np.log(r/np.sin(theta))


def hopf(t,omega=U,n=96):
    """Exact angular quadrature on S³ for drift omega*(Jx), J²=-I."""
    a,w=partition(0,min(pi/(2*np.sqrt(t)),10),n,[1.,3.,6.])
    th=2*np.sqrt(t)*a
    logp=-a*a+sphere_amp(th,t)
    radial_weight=(w*2*np.sqrt(t)*4*pi/(4*pi*t)**1.5*
                   np.sin(th)**2*np.exp(logp))
    eta,z=gauss(n)
    angle=2*omega*t
    cosa=(np.cos(th[:,None])*np.cos(angle)+
          np.sin(th[:,None])*np.sin(angle)*eta[None,:])
    th2=np.arccos(np.clip(cosa,-1,1))
    logratio=logp[:,None]+th2**2/(4*t)-sphere_amp(th2,t)
    sampled=float(radial_weight@(logratio@z)/(2*t))
    return (omega**2-sampled)/(2*omega**2*t), float(radial_weight.sum())


def odd_scaled(t,L,u=U,n=26,cut=2):
    """Exact parity-between loss on U(2) times t^(3/2) exp((L²+pi²)/(16t))."""
    # h/t = [L(s-L/2)+pi(theta-pi/2)]/(4t); x=(theta-pi/2)/(2sqrt(t)).
    # Keep x within +/- 9, z within +/- 50. Split at every change of bounds.
    bx=min(9.,pi/(4*np.sqrt(t)))
    spikes=[(a*.5*L**2+b*2*pi*np.sqrt(t)*bx)/(4*t)
            for a in (-1,1) for b in (-1,1)]
    limit=(.5*L**2+2*pi*np.sqrt(t)*bx)/(4*t)
    z,wz=zgrid(limit,n,spikes)
    low=np.maximum(-bx,(4*t*z-.5*L**2)/(2*pi*np.sqrt(t)))
    high=np.minimum(bx,(4*t*z+.5*L**2)/(2*pi*np.sqrt(t)))
    ax,wx=gauss(3*n)
    dx=(high-low)[:,None]/2
    x=dx*ax[None,:]+(high+low)[:,None]/2
    wt=wz[:,None]*dx*wx[None,:]
    theta=pi/2+2*np.sqrt(t)*x
    s=L/2+(4*t*z[:,None]-2*pi*np.sqrt(t)*x)/L
    if not (theta.min()>0 and theta.max()<pi and s.min()>-1.e-12
            and s.max()<L+1.e-12):
        raise ArithmeticError("quadrature outside chart")
    even=np.arange(-2*cut,2*cut+1,2)
    odd=even-1
    def parity(q,j):
        const=(sphere_amp(q,t)-q*q/(4*t)+(L**2+pi**2)/(16*t)-u*u*t/4)
        d=s[...,None]+L*j
        a=-d*d/(4*t)
        return (const+logsumexp(a+u*d/2,axis=-1),
                const+logsumexp(a-u*d/2,axis=-1))
    f0,r0=parity(theta,even)
    f1,r1=parity(pi-theta,odd)
    first,_=score_moments(np.stack((f0,f1),axis=-1),np.stack((r0,r1),axis=-1))
    return float(2/(pi*L)*np.sum(wt*np.sin(theta)**2*first))


def even_const(L,u=U):
    return 2*np.sqrt(pi)/L*(np.cosh(u*L)-1)


def odd_const(L,u=U):
    return 2*pi**1.5/np.hypot(L,pi)*(np.cosh(u*L/2)-1)


def log_parity_ratio(t,L,n=22):
    r=odd_scaled(t,L,n=n)/ring_scaled(t,2*L,n=n)[0]
    return np.log(r/t)-(pi**2-3*L**2)/(16*t)


def crossover(t,n=22):
    root=brentq(lambda L:log_parity_ratio(t,L,n),1.12,2.4,xtol=2.e-11)
    asym=np.sqrt(LCRIT**2-(16*t/3)*np.log(odd_const(LCRIT)/(t*even_const(LCRIT))))
    return float(root),float(asym)


def geometry_checks():
    records={}
    for a in (.3,.85,1.6,2.8):
        def analytic(p):return profile_formula(a,p)
        def numeric(p):return profile_integral(a,p)
        err=max(abs(numeric(p)/analytic(p)-1)for p in (1,2))
        assert err<3.e-10,(a,err)
        records[f"a={a:g}"]=dict(moment1=analytic(1),moment2=analytic(2),
                                relative_error=err)
    return records


def residual_ring(displacement,t,length,u=U,cut=4):
    # Lifted log ratio minus endpoint-only ratio. Work relative to k=0.
    terms_plus=np.full_like(displacement,-np.inf)
    terms_minus=np.full_like(displacement,-np.inf)
    for k in range(-cut,cut+1):
        if k==0: continue
        v=k*length
        exponent=-(2*displacement+v)*v/(4*t)
        terms_plus=np.logaddexp(terms_plus,exponent+u*v/2)
        terms_minus=np.logaddexp(terms_minus,exponent-u*v/2)
    return np.logaddexp(0,terms_minus)-np.logaddexp(0,terms_plus)


def exact_triple(t,length,u=U,n=24,chi=False):
    """Normalized moments Y and Y² for three consecutive frames of a ring.

    The total elapsed time is T=2t. Condition on the lifted increment d and
    integrate the exact Gaussian midpoint d/2 + sqrt(T/2) * Z, Z standard
    normal. Scale out sqrt(T)*exp(-length²/(16T)) analytically.
    """
    T=2*t
    z,wz=partition(max(-length**2/(8*T),-50.),50.,n,[-32,-16,-7,-3,0,3,7,16,32])
    y,wy=partition(-14.,14.,n,[-11,-8,-5,-2,0,2,5,8,11])
    wy=wy*np.exp(-y**2/2)/np.sqrt(2*pi)
    result=np.zeros(4)
    for sign in (-1.,1.):
        d=sign*(length/2+(4*T/length)*z)
        density=np.exp(-z-4*T*z*z/length**2+u*d/2-u*u*T/4)
        mid=d[:,None]/2+np.sqrt(T/2)*y[None,:]
        r=(residual_ring(d,T,length,u)[:,None]-residual_ring(mid,t,length,u)
           -residual_ring(d[:,None]-mid,t,length,u))
        val=psi(r)
        result+=np.array([(wz*density)@(score@wy)
                          for score in (val,val*val,-np.expm1(-val),np.expm1(-r)**2)])
    result*=4/length/np.sqrt(4*pi)
    check=(ring_scaled(T,length,u)[0]-np.sqrt(2)*np.exp(-length**2/(16*T))*
           ring_scaled(t,length,u)[0])
    return (result if chi else result[:3]),float(check)


def inference_from_ratio(r):
    def ratio(a):
        x=np.cosh(a)
        v=(x-1)/2
        return (x+1)*(x-np.log1p(v)/v)
    return float(2*brentq(lambda x:ratio(x)-r,1.e-4,10.))


def triple_limits(length,u=U):
    a=u*length/2
    z,w=zgrid(50.,56)
    p1,p2=two_profile(z,a)
    laplace=w@(-np.exp(-z)*np.expm1(-p1)-np.exp(z)*np.expm1(-p2))
    return 4/length/np.sqrt(4*pi)*np.array(
        [profile_formula(a),profile_formula(a,2),laplace])


def hopf_grid(t,n=26,v=7,m=12):
    """Joint angular grid for two isotropic S³ increments in the rotating frame.

    The increments U,V are unit quaternions. Only their scalar and axial
    components, and those of the product UV, are needed. Relative azimuth
    is uniform. Rotation about the axis does not affect these ratios.
    """
    b,w=partition(0,min(7.,pi/(2*np.sqrt(t))),n)
    th=2*np.sqrt(t)*b
    weights=(2*np.sqrt(t)*w*4*pi/(4*pi*t)**1.5*np.sin(th)**2*
             np.exp(-b*b+sphere_amp(th,t)))
    a,h=gauss(v)
    c=np.repeat(np.cos(th),v)
    s=np.repeat(np.sin(th),v)
    z=s*np.tile(a,n)
    r=s*np.tile(np.sqrt(1-a*a),n)
    weight=np.repeat(weights,v)*np.tile(h/2,n)
    az=(2*pi/m)*(np.arange(m)+.3)
    ct=np.outer(c,c)-np.outer(z,z)
    st=np.outer(c,z)+np.outer(z,c)
    rad=np.outer(r,r)
    c12=ct[...,None]-rad[...,None]*np.cos(az)
    z12=st[...,None]+rad[...,None]*np.sin(az)
    def logheat(x,h):
        theta=np.arccos(np.clip(x,-1.,1.))
        return -theta*theta/(4*h)+sphere_amp(theta,h)
    base=logheat(c,t)
    both=logheat(c12,2*t)
    joint=np.outer(weight,weight)/m
    assert abs(weight.sum()-1)<1.e-8,weight.sum()
    def transfer(q):
        def ratio(c,z,w,t):
            return logheat(c*np.cos(2*w)-z*np.sin(2*w),t)
        one=base-ratio(c,z,q,t)
        two=both-ratio(c12,z12,2*q,2*t)
        diff=one[:,None,None]+one[None,:,None]-two
        effect=psi(diff)
        centered=np.expm1(-diff)
        def avg(f):
            return np.sum(joint*f.sum(axis=-1))
        return np.array([avg(effect),avg(effect*effect),avg(centered**2),avg(centered)])
    return transfer


def hybrid_result(t,amp,n=26,v=7,m=12):
    length=2*LCRIT
    scale=np.sqrt(2*t)*np.exp(-length**2/(32*t))
    raw,_=exact_triple(t,length,n=24,chi=True)
    mean,second,_,chi=scale*raw
    var=second-mean**2
    ring=triple_limits(length)*scale
    f=hopf_grid(t,n=n,v=v,m=m)
    def components(a):
        r,r2,d,g=f(a*t)
        assert abs(g)<1.e-12, (a,g)
        return r,r2-r*r+chi*d
    pieces=np.array([components(a) for a in amp])
    return np.column_stack((amp,pieces,[mean]*len(amp),[var]*len(amp))),ring[:2]


def hybrid_transition():
    t=.02
    amp=np.geomspace(.00005,.85,24)
    rows,ring=hybrid_result(t,amp)
    ref,_=hybrid_result(t,amp[::7],n=32,v=9,m=18)
    error=np.max(abs(rows[::7]/ref-1))
    assert error<2.e-6,error
    times=np.array([.01,.012,.014,.016,.018,.020,.022,.024,.026,.028,.03])
    threshold=[]
    for dt in times:
        length=2*LCRIT
        scale=np.sqrt(2*dt)*np.exp(-length**2/(32*dt))
        a,b,_=triple_limits(length)*scale
        initial=np.array([np.sqrt(a/4),(b/80)**.25])/dt
        grid,_=hybrid_result(dt,initial)
        a0=np.array([grid[0,3],grid[1,4]])
        powers=np.array([.5,.25])
        adjust=(a0/np.array([grid[0,1],grid[1,2]]))**powers
        guess=initial*adjust
        grid2,_=hybrid_result(dt,guess)
        adjust2=(a0/np.array([grid2[0,1],grid2[1,2]]))**powers
        assert abs(adjust2-1).max()<.001,adjust2
        threshold.append([dt,*initial,*(guess*adjust2)])
    fig,(p,q)=panel_pair()
    smooth=np.geomspace(amp[0],amp[-1],160)
    raw=np.array(threshold)
    line=np.linspace(.01,.03,160)
    scale=np.sqrt(2*line)*np.exp(-(2*LCRIT)**2/(32*line))
    const=triple_limits(2*LCRIT)
    points=[]
    for j,den,power,label,color,shape in [
             (1,4,2,"Mean",NAVY,"o"),(2,80,4,"Variance",TEAL,"s")]:
        r=den*(smooth*t)**power
        p.plot(smooth,r/(ring[j-1]+r),color=color,lw=1.3,label=label)
        p.plot(amp,rows[:,j]/(rows[:,j]+rows[:,j+2]),ls="none",color=color,
               marker=shape,ms=3.,mew=.75,mfc="white")
        y=(const[j-1]*scale/den)**(1/power)/line
        points.append(y)
        q.semilogy(line,y,color=color,lw=1.4,label=label)
        q.semilogy(raw[:,0],raw[:,j+2],ls="none",marker=shape,ms=3.45,
                   color=color,mew=.87,mfc="white")
    p.axhline(.5,color=MUTED,linestyle=(0,(3,3)),lw=.72,zorder=0)
    p.set(xscale="log",xlim=(.00004,1.),ylim=(-.057,1.057),yticks=[0,.25,.5,.75,1],
          xticks=[.0001,.001,.01,.1,1.],ylabel="Fraction due to rotation",
          xlabel=r"Rotation amplitude  $\varepsilon$")
    p.minorticks_off()
    p.legend(loc="center",bbox_to_anchor=(.495,.475),handlelength=1.6,
             facecolor="white",frameon=True,framealpha=1.,edgecolor="white")
    q.fill_between(line,points[0],points[1],color="#E4F1F0",zorder=-2)
    q.set(ylim=(1.e-8,1.8),xlim=(.0095,.0305),
          xticks=[.01,.015,.02,.025,.03],yticks=[1.e-8,1.e-6,1.e-4,.01,1.],
          ylabel=r"Crossover  $\varepsilon$",xlabel=r"Sampling interval  $t$")
    q.minorticks_off()
    q.text(.014,.00012,"Rotation sets the mean",color=TEAL,fontsize=6.1,
           rotation=28,rotation_mode="anchor")
    q.text(.0145,.000032,"Winding sets the variance",color=TEAL,fontsize=6.1,
           rotation=28,rotation_mode="anchor")
    save(fig,"hybrid")
    return dict(t=t,columns=["epsilon","extra_mean","extra_variance",
              "circle_mean","circle_variance"],rows=rows.tolist(),
              threshold_columns=["t","mean_leading","variance_leading",
                          "mean_interpolated","variance_interpolated"],
              threshold_rows=threshold,refinement=float(error))


def levy_branch(A,extent=8.):
    # Density for pushing exp(-z) dz through psi(log((1+e^(2z+A))/(1+e^(2z)))).
    z=np.linspace(-extent,4.7,2400)
    q=np.exp(2*z)
    r=np.log1p(np.expm1(A)*q/(1+q))
    y=psi(r)
    dr=2*q*np.expm1(A)/((1+q)*(1+q*np.exp(A)))
    dy=-np.expm1(-r)*dr
    return y,np.exp(-z)/dy


def panel_pair():
    fig,axes=plt.subplots(1,2,figsize=(6.92,2.07))
    fig.subplots_adjust(left=.086,right=.977,bottom=.223,top=.921,wspace=.355)
    for ax,letter in zip(axes,["(a)","(b)"]):
        ax.grid(axis="y",linewidth=.5,color="#E2E9EE")
        ax.set_axisbelow(True)
        ax.text(-.184,1.01,letter,transform=ax.transAxes,fontweight="bold")
    return fig,axes


def make_crossover():
    L=LCRIT
    times=np.geomspace(.001,.07,21)
    rows=[]
    for t in times:
        sphere,mass=hopf(t)
        even=ring_scaled(t,2*L)[0]/even_const(L)
        odd=odd_scaled(t,L)/odd_const(L)
        root,asym=crossover(t,n=26)
        rows.append([t,sphere,even,odd,root,asym])
        assert abs(mass-1)<1.e-10
    a=np.array(rows)
    fig,(p,q)=panel_pair()
    for j,name,c,sym in [(1,r"Local rotation on $S^3$",GOLD,"^"),
                         (2,r"Two windings",NAVY,"o"),(3,r"One winding",TEAL,"s")]:
        p.plot(a[:,0],a[:,j],color=c,marker=sym,markersize=2.95,
               markeredgewidth=.8,markerfacecolor="white",linewidth=1.1,label=name)
    p.axhline(1.,linewidth=.7,color=MUTED,linestyle=(0,(3,3)),zorder=0)
    p.set(xscale="log",xlim=(.00091,.078),ylim=(.921,1.024),
          yticks=[.94,.96,.98,1.,1.02],xticks=[.001,.003,.01,.03,.07],
          xlabel=r"Sampling interval  $t$",ylabel="Loss / leading prediction")
    p.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    p.minorticks_off()
    p.legend(loc="lower left",handlelength=1.6,borderaxespad=.15,labelspacing=.25)
    q.plot(a[:,0],a[:,5],color=RUST,lw=1.5,label="Asymptotic crossing")
    q.scatter(a[:,0],a[:,4],s=10,facecolors="white",edgecolors=NAVY,
              linewidths=.85,zorder=3,label="Integrated crossing")
    q.axhline(LCRIT,color=MUTED,lw=.85,linestyle=(0,(3.,3.)))
    q.text(.067,LCRIT+.014,r"$L_c=\pi/\sqrt{3}$",ha="right",fontsize=7,color=MUTED)
    q.text(.043,1.758,"One winding",color=TEAL,fontsize=7)
    q.text(.002,1.684,"Two windings",color=NAVY,fontsize=7)
    q.set(xlim=(-.001,.073),ylim=(1.61,1.855),xlabel=r"Sampling interval  $t$",
          ylabel=r"Axial length  $L$",xticks=[0,.02,.04,.06],
          yticks=[1.65,1.70,1.75,1.8,1.85])
    q.legend(loc="lower left",handlelength=1.4,borderaxespad=.1,labelspacing=.25)
    save(fig,"winding")
    return rows


def make_triples():
    length=2*LCRIT
    A=length*U
    limits=triple_limits(length)
    rows=[]
    for t in np.geomspace(.001,.04,18):
        f,check=exact_triple(t,length,n=23)
        assert abs(f[0]-check)<2.e-7,(t,f[0],check)
        rows.append([t,*f,check,inference_from_ratio(f[1]/f[0])])
    data=np.array(rows)
    fig,(p,q)=panel_pair()
    for label,j,color,marker in [(r"Mean",1,NAVY,"o"),(r"Second moment",2,RUST,"s"),
                              (r"Laplace deficit",3,TEAL,"^")]:
        p.plot(data[:,0],data[:,j]/limits[j-1],marker=marker,ms=3.,mew=.75,
               mfc="white",color=color,lw=1.05,label=label)
    p.axhline(1.,color=MUTED,linewidth=.7,linestyle=(0,(3,3)),zorder=0)
    p.set(xlim=(.00092,.046),xscale="log",ylim=(.829,1.018),yticks=[.85,.9,.95,1],
          xlabel=r"Sampling interval  $t$",ylabel="Value / leading prediction",
          xticks=[.001,.003,.01,.03])
    p.xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    p.minorticks_off()
    p.legend(loc="lower left",labelspacing=.3,handlelength=1.6,borderaxespad=.2)
    for sign,c,label in [(1,NAVY,r"$+A$"),(-1,TEAL,r"$-A$")]:
        y,d=levy_branch(sign*A)
        q.loglog(y,d,color=c,lw=1.3,label=label)
        q.axvline(psi(np.array(sign*A)),color=c,alpha=.55,lw=.7,linestyle=(0,(2,3)))
    u=np.geomspace(.0001,.08,24)
    q.loglog(u,.032*u**(-1.25),ls=(0,(3,2)),color=INK,lw=1.)
    q.text(.00075,6.,r"$y^{-5/4}$",fontsize=8,color=INK)
    q.set(xlim=(.0001,50),ylim=(.003,5e5),xlabel=r"Jump size  $y$",
          ylabel="Intensity density",xticks=[.0001,.01,1,10],yticks=[.01,1,100,1.e4])
    q.minorticks_off()
    q.legend(loc="upper center",bbox_to_anchor=(.57,1.),handlelength=1.6,borderaxespad=.2)
    save(fig,"rare")
    return limits,rows


def main():
    data={"python":sys.version.split()[0],"numpy":np.__version__,
          "scipy":scipy.__version__,"matplotlib":mpl.__version__,
          "cpu_threads":4,"drift":U,"L_critical":LCRIT}
    data["profile_moments"]=geometry_checks()
    L=LCRIT
    data["critical_coefficients"]=dict(two_turns=even_const(L),one_turn=odd_const(L))
    records=[]
    for t in (.001,.01,.04,.07):
        cross,_=crossover(t,n=26)
        cross2,_=crossover(t,n=35)
        integ=odd_scaled(t,L)
        refined=odd_scaled(t,L,n=36,cut=3)
        mom,identity=exact_triple(t/2,2*L,n=30)
        alt,_=exact_triple(t/2,2*L,n=22)
        errors=[abs(cross-cross2),abs(integ/refined-1),
                abs(mom[0]/identity-1),np.max(abs(alt/mom-1))]
        assert max(errors)<1.e-6, (t,errors)
        records.append(dict(t=t,crossover_refinement=errors[0],
                 odd_refinement_relative=errors[1],triple_chain_relative=errors[2],
                 triple_refinement_relative=errors[3]))
    data["checks"]=records
    data["model_columns"]=["t","hopf_normalized","even_normalized","odd_normalized",
                           "crossover_quadrature","crossover_asymptotic"]
    data["models"]=make_crossover()
    limits,rows=make_triples()
    data["circle_circumference"]=2*LCRIT
    data["actual_affinity"]=2*LCRIT*U
    data["triple_limits"]=limits.tolist()
    data["triple_columns"]=["t","mean_scaled","second_moment_scaled",
                 "one_minus_laplace_scaled","bridge_chain_check","asymptotic_affinity"]
    data["triples"]=rows
    data["hybrid"]=hybrid_transition()
    (OUT/"geometry_checks.json").write_text(
       json.dumps(data,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    print("Integrated four short-time models and the three-frame conditional law.")
    print("Critical length:",LCRIT,"  Crossover rows:",len(data["models"]))
    print("Smallest interval:",rows[0],"  limiting moments:",limits)


if __name__=="__main__":
    main()
