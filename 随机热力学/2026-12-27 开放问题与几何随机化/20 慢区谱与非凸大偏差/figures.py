"""Deterministic checks and figures for fluctuation_proofs.tex.

Use Python with NumPy, SciPy and Matplotlib. Run in this file's folder.
No data downloads. Uses one CPU thread. Run spherical_tails.py first.
The renewal check is a separate process, not a simulation of the diffusion.
The independent spherical calculation uses a smooth transverse S^3 clock.
"""
import os
for _name in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[_name] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
from pathlib import Path
import csv, math
import numpy as np
from scipy import special, linalg
from numpy.polynomial.legendre import leggauss
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
from matplotlib.lines import Line2D

BASE = Path(__file__).resolve().parent
ELL, KAPPA, ETA = 1/20, 1/5, 1/100
A = KAPPA - ELL
YTEST = 1/8
NAVY, CYAN, ORANGE, GRAY = "#183850","#087e83","#b74825","#748394"
plt.rcParams.update({
 "font.family":"DejaVu Sans","font.size":8.2,"axes.labelsize":8.4,
 "axes.titlesize":8.8,"xtick.labelsize":7.2,"ytick.labelsize":7.2,
 "legend.fontsize":7.4,"axes.titlelocation":"left","axes.titleweight":"bold",
 "axes.spines.top":False,"axes.spines.right":False,"axes.edgecolor":"#8598a6",
 "axes.labelcolor":NAVY,"axes.titlecolor":NAVY,"xtick.color":NAVY,"ytick.color":NAVY,
 "axes.grid":False,"pdf.fonttype":42,"ps.fonttype":42,"savefig.facecolor":"white",
 "mathtext.fontset":"dejavusans","axes.linewidth":0.65,"xtick.major.width":0.65,
 "ytick.major.width":0.65,"xtick.major.size":2.6,"ytick.major.size":2.6,
 "legend.frameon":False,"text.color":NAVY,
})

def dump(name, rows):
    with (BASE/name).open("w",encoding="utf8",newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

def j_visible(y):
    return (np.sqrt(y)-1)**2/2

def jk(y, k):
    if k >= .5:
        return j_visible(y)
    d = 1-2*k
    return np.where(y <= d*d, k-k*y/d, j_visible(y))

def rate(y, model):
    j = np.minimum(j_visible(y), A + jk(y, ELL))
    if model == "B":
        j = np.minimum(j, ETA + jk(y, KAPPA))
    return j

def prefix(x, model):
    f = np.minimum(.5*x, A + ELL*x)
    if model == "B":
        f = np.minimum(f, ETA + KAPPA*x)
    return f

def reconstruct(y, x, r):
    return np.min(r[None,:] + (np.sqrt(1-x)[None,:] - np.sqrt(y)[:,None])**2/2, axis=1)

def pressure(z, model):
    assert np.max(z) < .5
    return np.maximum(z/(1-2*z), -prefix(1,model))

def weights_rates(tau, model):
    w, wa = math.exp(-ETA*tau), math.exp(-A*tau)
    return np.array([1-w-wa,wa,w]),np.array([.5,ELL,KAPPA if model=="B" else .5])

def renewal_tail(tau, y, model, nscale=8):
    """P(D+L_(y*tau)>tau) by a positive phase-count recursion.

    D is the initial stationary exponential mixture and L is an independent
    compound Poisson clock. Exp(k_i) splits into Geometric(k_i/kbar) many
    Exp(kbar) phases. The tail of Gamma(n,kbar) is gammaincc(n,kbar*tau).
    The returned log bound concerns truncation, not roundoff.
    """
    w,k = weights_rates(tau,model)
    kbar=.5
    p = k/kbar
    q = 1-p
    lam = y*tau*w*k
    nmax = int(nscale*tau)+35
    assert w.min()>0 and lam.sum()<700
    vals = np.zeros(nmax+1)
    f = math.exp(-lam.sum())
    # Explicit three-component scalar loops remove interpreter/BLAS overhead.
    a0=a1=a2=b0=b1=b2=0.0
    p0,p1,p2 = map(float,p)
    q0,q1,q2 = map(float,q)
    u0,u1,u2 = map(float,w*p)
    v0,v1,v2 = map(float,lam*p)
    for n in range(1,nmax+1):
        a0,a1,a2=f+q0*a0,f+q1*a1,f+q2*a2
        b0,b1,b2=a0+q0*b0,a1+q1*b1,a2+q2*b2
        f=(v0*b0+v1*b1+v2*b2)/n
        vals[n]=u0*a0+u1*a1+u2*a2
    surv=special.gammaincc(np.arange(1,nmax+1),kbar*tau)
    prob=float(np.dot(vals[1:],surv))
    assert 0 < prob <= 1+2e-12
    exponent=-math.log(prob)/tau
    z=1.08
    gz=p*z/(1-q*z)
    assert np.min(1-q*z)>0
    log_bound=math.log(w@gz)+np.dot(lam,gz-1)-(nmax+1)*math.log(z)
    return exponent,log_bound-math.log(prob),abs(1-vals.sum())

def theory_checks():
    assert abs(rate(YTEST,"C")-139/720)<2e-15
    assert abs(rate(YTEST,"B")-101/600)<2e-15
    assert abs(rate(YTEST,"C")-rate(YTEST,"B")-89/3600)<2e-15
    assert abs(prefix(1,"B")-prefix(1,"C"))<2e-15
    assert abs(ETA/(.5-KAPPA)-1/30)<2e-15
    assert abs(ETA/(1-2*KAPPA)-1/60)<2e-15
    y=np.linspace(0,1,501)
    z=np.linspace(-8,.49,1201)
    assert np.array_equal(pressure(z,"B"),pressure(z,"C"))
    print("Terminal tail gap", rate(YTEST,"C")-rate(YTEST,"B"))
    rows=[]
    for m in ["B","C"]:
        j=rate(y,m)
        # The infimum is attained by one of these per-label optimizers.
        x_opt=np.stack([0*y,np.maximum(1-y/(1-2*ELL)**2,0),
                           np.maximum(1-y/(1-2*KAPPA)**2,0)],axis=1)
        exact=np.min(prefix(x_opt,m)+
                     (np.sqrt(1-x_opt)-np.sqrt(y)[:,None])**2/2,axis=1)
        assert np.max(abs(exact-j))<2e-15
        for size in [8,16,32,64,128,256,512,1024,2048]:
            grid=np.linspace(0,1,size+1)
            err=reconstruct(y,grid,prefix(grid,m))-j
            assert err.min()>-1e-13 and err.max()<=.5/size+1e-12
            rows.append(dict(model=m,intervals=size,max_error=float(err.max()),
                        bound=.5/size,max_error_y=float(y[np.argmax(err)])))
    dump("reconstruction.csv", rows)
    for k in np.linspace(.01,.49,61):
        assert np.min(jk(y,k)-2*k*j_visible(y)) >=-1e-14
    # Check the sample-complexity optimization over a dense design grid.
    grid=np.linspace(0,1,3601)[:,None]
    H=ETA+grid*jk(y,KAPPA)
    G=np.minimum(np.minimum(H,grid*j_visible(y)), A+grid*jk(y,ELL))
    q=2*H-G
    loc=np.unravel_index(q.argmin(),q.shape)
    print("Hellinger lower exponent, x, y",q[loc],float(grid[loc[0],0]),float(y[loc[1]]))
    assert abs(q.min()-1/60)<1e-13
    print("Uniform prefix reconstruction passed for both models.")

def renewal_checks():
    # At y=0 there are no later jumps. This check is analytic.
    for tau in [40,80,160,320,640,1280]:
        for m in ["B","C"]:
            w,k=weights_rates(tau,m)
            exact=special.logsumexp(np.log(w)-k*tau)
            exp,_,_=renewal_tail(tau,0,m,nscale=12)
            assert abs(exp*tau+exact)<2e-10
    results=[]
    for tau in [80,120,160,240,320,480,640,960,1280,1600,2000,2400,3000]:
        for m in ["B","C"]:
            val,err,mass=renewal_tail(tau,YTEST,m)
            assert err< -27 and mass<3e-11
            check=renewal_tail(tau,YTEST,m,nscale=10)[0]
            assert abs(check-val)<5e-13
            results.append(dict(model=m,tau=tau,y=YTEST,
                         negative_log_probability_per_tau=val,
                         limiting_rate=float(rate(YTEST,m)),
                         log_relative_truncation_bound=err,
                         mass_defect=mass))
    dump("renewal.csv",results)
    for v in results[-2:]:
        print("Renewal check",v["model"],v["tau"],v["negative_log_probability_per_tau"],
              "target",v["limiting_rate"])
    return results


def bump_rule(n):
    """Positive radial quadrature. All angular variables are integrated analytically."""
    x,w=leggauss(n)
    q=w*np.exp(-1/(1-x*x))
    return x,q/q.sum()

def sphere_sign_ratio(a,kappa=KAPPA,nr=72,nt=72,lam=1.,sigma=4.):
    """Smooth S^3 transverse clock. Evaluate a sign-probability difference / w.

    Each candidate has one visible north shell and one hidden south shell.
    The two hidden radii differ. The comparison via the common unnormalized
    clock removes catastrophic cancellation when w is exponentially small.
    """
    h_c,h_b=1.,1/(2*kappa)
    w=math.exp(-ETA/a)
    base=a
    w0=1-base-w
    D,q=bump_rule(nr)
    R0=(np.pi/2)*a*w0*(1+a*D)
    wt0=w0*q
    rB=(np.pi/2)*a*w*(1+a*D)/h_b
    rC=(np.pi/2)*a*w*(1+a*D)/h_c
    assert min(R0.min(),rB.min(),rC.min())>0
    x,w_arg=leggauss(nt)
    z=(1+x)/2
    angles=(np.pi/2)*z**3
    result=0.
    for phi,angular_weight in zip(angles,3*w_arg*z*z/4):
        v=sigma/(4*np.sin(phi)**2)
        rho=v+a*lam*base
        omega=np.sqrt(2*rho-1.)
        c0=v/rho
        def kernel(s,t,opposite=False):
            # With s,t as distances to their respective poles,
            # the formula avoids subtracting a tiny south radius from pi.
            S=s[:,None]; V=t[None,:]
            if opposite:
                lo,hi=S,V
                dist=np.pi-S-V
            else:
                lo,hi=np.minimum(S,V),np.pi-np.maximum(S,V)
                dist=np.abs(S-V)
            e=lambda d:-np.expm1(-2*omega*d)
            return np.pi*np.exp(-omega*dist)*e(lo)*e(hi)/(
                2*omega*e(np.pi)*np.sin(S)*np.sin(V))
        k00=kernel(R0,R0)
        b0=np.eye(nr)+a*lam*k00*wt0[None,:]
        g0=linalg.solve(b0,c0*np.ones(nr),check_finite=False)
        def averaged(south):
            ks0=kernel(south,R0,opposite=True)
            kss=kernel(south,south)
            gbase=c0-a*lam*ks0@(wt0*g0)
            M=np.block([[b0,a*lam*ks0.T*(w*q)[None,:]],
              [a*lam*ks0*wt0[None,:],np.eye(nr)+a*lam*kss*(w*q)[None,:]]])
            g=linalg.solve(M,c0*np.ones(2*nr),check_finite=False)[nr:]
            assert np.min(g)>0 and np.max(g)<1+1e-10
            return q@(g*gbase)
        result+=angular_weight*(averaged(rC)-averaged(rB))
    return float(result)

def spherical_checks():
    rows=[]
    for k in [.2,.35]:
        for n in [12,20,32,50,80,125,200,320,500,800,1250,2000,3200,5000]:
            val=sphere_sign_ratio(1/n,k,nr=72,nt=64)
            smaller=sphere_sign_ratio(1/n,k,nr=36,nt=32)
            target=.5*(1/(1+k)-1/(1+.5))
            assert val>0 and abs(val-smaller)<1e-4
            if n==5000:
                print("Sphere check",k,n,val,"target",target,
                      "quadrature shift",val-smaller)
                assert abs(val/target-1)<.003
            rows.append(dict(kappa=k,inverse_a=n,weight=math.exp(-ETA*n),
                    normalized_sign_difference=val,prediction=target,
                    absolute_grid_change=abs(val-smaller)))
    dump("spherical.csv",rows)
    print("Max grid shift",max(item["absolute_grid_change"] for item in rows))
    return rows


def gridlines(ax):
    ax.set_axisbelow(True)
    ax.grid(axis="y",color="#e5edf1",linewidth=.5)
    ax.tick_params(axis="both", direction="out",pad=2)

def figsave(fig,name):
    fig.savefig(BASE/(name+".pdf"),metadata={"Creator":"Matplotlib","Title":name,
                "CreationDate":None,"ModDate":None})
    plt.close(fig)

def branch_figure():
    fig,axes=plt.subplots(2,1,figsize=(3.42,3.66))
    fig.subplots_adjust(left=.146,right=.974,bottom=.109,top=.925,hspace=.64)
    x=np.linspace(0,1,1301)
    y=np.linspace(0,.44,1301)
    a,b=axes
    for ax in axes:gridlines(ax)
    a.set_title("(a)  Prefix sign exponent",pad=4)
    a.set_xlabel("fraction of record  "+r"$x$",labelpad=1)
    a.set_ylabel(r"$F(x)$",labelpad=2)
    a.fill_between(x,prefix(x,"B"),prefix(x,"C"),color="#e6f2ee",lw=0)
    a.plot(x,prefix(x,"C"),color=NAVY,lw=1.35)
    a.plot(x,prefix(x,"B"),color=ORANGE,lw=1.35,ls=(0,(4,1.6)))
    a.plot([1],[KAPPA],"o",ms=3.8,color=CYAN)
    a.annotate("same endpoint",xy=(.986,.2),xytext=(.595,.108),
              fontsize=7.3,color=CYAN,arrowprops=dict(arrowstyle="-",color=CYAN,
              lw=.68,shrinkA=2,shrinkB=3))
    a.text(.155,.149,"C",weight="bold",color=NAVY)
    a.text(.393,.046,"B",weight="bold",color=ORANGE)
    a.set(xlim=(0,1.025),ylim=(0,.215),yticks=[0,.05,.10,.15,.20],
          xticks=np.arange(6)/5)
    b.set_title("(b)  Terminal lower-tail exponent",pad=4)
    b.set_xlabel(r"entropy / mean  $y$",labelpad=1)
    b.set_ylabel(r"$J(y)$",labelpad=2)
    jc,jb=rate(y,"C"),rate(y,"B")
    jh=jk(y,KAPPA)
    b.fill_between(y,jb,jc,color="#e6f2ee",lw=0)
    b.plot(y,jc,color=NAVY,lw=1.35,label="C")
    b.plot(y,jb,color=ORANGE,lw=1.35,ls=(0,(4,1.6)),label="B")
    b.plot(y,jh,color=GRAY,lw=1.05,ls=(0,(1.2,1.45)),label="convex envelope")
    b.plot([YTEST,YTEST],[rate(YTEST,"B"),rate(YTEST,"C")],"-o",lw=.85,
           ms=2.4,color=CYAN,zorder=5)
    b.annotate(r"$y=1/8$",xy=(YTEST,.183),xytext=(.232,.196),
               fontsize=7.2,color=CYAN,arrowprops=dict(arrowstyle="-",
               lw=.68,color=CYAN,shrinkA=2,shrinkB=2))
    b.legend(loc="lower left",fontsize=6.9,handlelength=1.9,
             borderaxespad=.28,handletextpad=.6,labelspacing=.2)
    b.set(xlim=(0,.44),ylim=(.043,.211),yticks=[.05,.10,.15,.20],
          xticks=[0,.1,.2,.3,.4])
    figsave(fig,"branches")

def testing_figure():
    fig,ax=plt.subplots(figsize=(3.42,1.86))
    fig.subplots_adjust(left=.146,right=.967,bottom=.218,top=.934)
    k=np.linspace(0,.487,1501)
    curve=np.minimum(2,1/(1-2*k))
    gridlines(ax)
    ax.fill_between(k,1,curve,color="#e6f2ee")
    ax.axvline(.25,ymin=.23,ls=(0,(1.5,2)),lw=.75,color=GRAY)
    ax.plot(k,curve,color=ORANGE,lw=1.45)
    ax.plot(k,1+0*k,color=NAVY,lw=1.35)
    ax.plot([.2],[5/3],"o",color=CYAN,ms=4)
    ax.annotate("example",xy=(.2,5/3),xytext=(.055,1.801),fontsize=7.1,
             color=CYAN,arrowprops=dict(arrowstyle="-",color=CYAN,lw=.65,
             shrinkA=2,shrinkB=2))
    ax.text(.281,1.798,"one-sided bit",color=ORANGE,weight="bold",fontsize=7.2)
    ax.text(.163,1.106,"magnitude bit or full path",color=NAVY,
             weight="bold",fontsize=7.1)
    ax.set(xlim=(0,.49),ylim=(.945,2.065),yticks=[1,1.25,1.5,1.75,2],
           xticks=[0,.1,.2,.25,.3,.4])
    ax.set_xticklabels(["0","0.1","0.2","0.25","0.3","0.4"])
    ax.set_xlabel(r"hidden release rate  $\kappa$",labelpad=1.5)
    ax.set_ylabel(r"sample exponent / $\eta$",labelpad=2)
    figsave(fig,"testing")

def checks_figure(renewal,spherical):
    fig,axes=plt.subplots(1,2,figsize=(6.27,2.34))
    fig.subplots_adjust(left=.086,right=.979,bottom=.208,top=.853,wspace=.35)
    a,b=axes
    for ax in axes:
        gridlines(ax)
        ax.set_xscale("log")
    a.set_title("(a)  Renewal clock, terminal tail",pad=5)
    b.set_title(r"(b)  Smooth transverse $\mathbb{S}^3$, sign bit",pad=5)
    for model,col in [("C",NAVY),("B",ORANGE)]:
        records=[d for d in renewal if d["model"]==model]
        T=[d["tau"] for d in records]
        J=[d["negative_log_probability_per_tau"] for d in records]
        a.plot(T,J,"-o",ms=3.0,color=col,lw=1.08,markeredgewidth=0)
        a.axhline(records[-1]["limiting_rate"],color=col,lw=.75,ls=(0,(3,2.4)))
    a.text(85,.175,"C",color=NAVY,weight="bold")
    a.text(128,.139,"B",color=ORANGE,weight="bold")
    a.set(ylim=(.12,.198),yticks=[.12,.14,.16,.18,.19])
    a.set_xlabel(r"scaled duration  $\tau$",labelpad=1.5)
    a.set_ylabel(r"$-\log P\,/\,\tau$",labelpad=2)
    for k,col in [(.2,ORANGE),(.35,NAVY)]:
        records=[d for d in spherical if d["kappa"]==k]
        T=[d["inverse_a"] for d in records]
        D=[d["normalized_sign_difference"] for d in records]
        b.plot(T,D,"-o",ms=3.0,color=col,lw=1.08,markeredgewidth=0)
        b.axhline(records[-1]["prediction"],color=col,lw=.75,ls=(0,(3,2.4)))
    b.text(85,.095,r"$\kappa=0.20$",color=ORANGE)
    b.text(60,.051,r"$\kappa=0.35$",color=NAVY)
    b.set(ylim=(.028,.118),yticks=[.04,.06,.08,.10])
    b.set_xlabel(r"inverse scale  $1/a$",labelpad=1.5)
    b.set_ylabel(r"sign-probability gap / $w$",labelpad=2)
    figsave(fig,"verification")

def tail_figure():
    # The files below are produced by spherical_tails.py.
    with (BASE/"sphere_curve.csv").open(encoding="utf8") as inp:
        curve=[{k:float(v) for k,v in r.items()} for r in csv.DictReader(inp)]
    with (BASE/"sphere_gap.csv").open(encoding="utf8") as inp:
        gaps=[{k:float(v) for k,v in r.items()} for r in csv.DictReader(inp)]
    fig,axes=plt.subplots(1,2,figsize=(6.64,2.38))
    fig.subplots_adjust(left=.093,right=.975,bottom=.212,top=.857,wspace=.375)
    a,b=axes
    for ax in axes:gridlines(ax)
    a.set_title(r"(a)  Entropy tails on $\mathbb{S}^1\times\mathbb{S}^3$",pad=4)
    b.set_title("(b)  Departure from the chord",pad=4)
    x=np.array([r["y"] for r in curve])
    z=np.array([r["entropy_cost"] for r in curve])
    g=np.linspace(.026,.393,500)
    ystar=(.7-np.sqrt(.056))**2
    j=np.where(g<ystar,.19-.15*g/.7,j_visible(g))
    a.plot(g,j,color=NAVY,lw=1.3,label="limit")
    linear=z[0]+(x-x[0])/(x[-1]-x[0])*(z[-1]-z[0])
    a.plot(x,linear,color=GRAY,ls=(0,(3,1.6)),lw=1.05,label="chord")
    a.plot(x,z,"o",ms=3.2,mew=0,color=ORANGE,label=r"$\tau=600$")
    a.plot([ystar,ystar],np.sort([np.interp(ystar,x,z),np.interp(ystar,x,linear)]),
           color=CYAN,lw=1.5)
    a.text(ystar-.045,.107,r"$\Delta_\tau$",color=CYAN,fontsize=7.6)
    a.set(xlim=(.016,.403),ylim=(.063,.19),yticks=[.08,.10,.12,.14,.16,.18],
          xticks=[.03,.1,.2,.3,.3844])
    a.set_xticklabels(["0.03","0.1","0.2","0.3","0.384"])
    a.set_xlabel(r"entropy / mean  $y$",labelpad=1.4)
    a.set_ylabel(r"$-\log P(S_T\leq y\,\langle S_T\rangle)\,/\,\tau$",labelpad=2)
    a.legend(loc="lower left",fontsize=7.05,borderaxespad=.15,labelspacing=.25)
    t=[r["tau"] for r in gaps]
    de=[r["entropy_gap"] for r in gaps]
    b.axhline(0,color=GRAY,lw=.65)
    b.axhline(gaps[0]["limiting_gap"],color=NAVY,lw=1.2)
    b.plot(t,de,"-o",lw=1.05,ms=3.7,mew=0,color=ORANGE)
    b.text(330,.0160,"limiting gap",color=NAVY,fontsize=7.5)
    b.text(356,.0027,"finite duration",color=ORANGE,fontsize=7.5)
    b.set(xlim=(93,620),ylim=(-.0031,.0198),xticks=[120,240,360,480,600],
           yticks=[0,.005,.01,.015])
    b.set_xlabel(r"scaled duration  $\tau$",labelpad=1.4)
    b.set_ylabel(r"gap  $\Delta_\tau$",labelpad=2)
    figsave(fig,"spherical_tails")


if __name__=="__main__":
    theory_checks()
    renewal=renewal_checks()
    spherical=spherical_checks()
    branch_figure()
    testing_figure()
    checks_figure(renewal,spherical)
    tail_figure()
    print("Done.")
