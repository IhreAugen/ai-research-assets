"""Stationary time-change checks on S^1 x S^D. CPU only, no random draws.

Run with the data_science environment. All outputs go next to this script.
A positive radial finite-volume resolvent, Fourier inversion, and one common
angular quadrature give entropy tilts, Hellinger, Bayes, and mutual information.
No limiting formula enters the forward calculations.
"""
import os
for _k in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_k]="1"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
os.environ["MPLBACKEND"]="Agg"
import csv, math
from pathlib import Path
from functools import lru_cache
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import gammaln, erfc
from scipy.integrate import quad
import matplotlib as mpl
import matplotlib.pyplot as plt
BASE=Path(__file__).resolve().parent
PI=np.pi
SIG=4.0
LOG2=math.log(2)
ZETA=1.
ZBUMP=quad(lambda z:math.exp(-1/(1-z*z)), -1,1,epsabs=1e-14)[0]
def F(z):
    return np.exp(-1/(1-z*z))/ZBUMP
def sphere_factor(D):
    return np.exp(gammaln((D+1)/2)-gammaln(D/2))/np.sqrt(PI)

@lru_cache(None)
def K(D,beta):
    """Local, weak information coefficient. Z is a standard normal."""
    v=SIG*sphere_factor(D)/2
    def integ(z):
        f=F(z)
        t=beta*np.sqrt(f/v)
        return np.sqrt(2*v*f/PI)*np.exp(-t*t/2)-f*beta*erfc(t/np.sqrt(2))
    return quad(integ,-1,1,epsabs=2e-13)[0]

@lru_cache(None)
def rule(n):
    x,w=leggauss(n)
    return (1+x)/2,w/2

def radial(D,e,n,delta,zeta=ZETA):
    """Cell masses, laboratory masses, face conductances and Green scale.

    n controls resolution. Interior and exterior grids cluster on both sides
    of the shell. The far field is geometric out to the opposite pole.
    """
    eta=e**zeta
    a,b=e*(1-eta),e*(1+eta)
    y=np.linspace(-1,1,4*n+1)
    def cluster(edge):
        # Spread points geometrically outward from each face. The first
        # spacing resolves even the epsilon^2 layer in transverse D=3.
        d=e*eta/(2*n)
        v=np.geomspace(d,edge,int(.55*n*np.log(edge/d))+2)
        return np.r_[0,v]
    inside=a-cluster(a)[::-1]
    i0=len(inside)-1
    shell=e*(1+eta*y)
    near=b+cluster(2*e-b)
    far=np.geomspace(2*e,PI,int(n*np.log(PI/(2*e)))+2)
    faces=np.r_[inside[:-1],shell[:-1],near[:-1],far]
    width=np.diff(faces)
    assert np.min(width)>0
    ctr=faces[:-1]+width/2
    C=sphere_factor(D)
    xx,ww=rule(5)
    vol=C*width*(np.sin(faces[:-1,None]+width[:,None]*xx)**(D-1)@ww)
    vol/=vol.sum()
    fp=np.zeros_like(vol)
    fp[i0:i0+4*n]=np.diff(y)*(F(y[:-1,None]+np.diff(y)[:,None]*xx)@ww)
    fp/=fp.sum()
    lab=delta*vol+(1.-delta)*fp
    flux=.5*C*np.sin(faces[1:-1])**(D-1)/np.diff(ctr)
    d=lab-vol
    centered=np.where(faces[1:-1]<PI/2,np.cumsum(d)[:-1],
                      -np.cumsum(d[::-1])[-2::-1])
    c=(1/np.sum(centered**2/(2*flux))) if delta<1 else np.inf
    assert abs(lab.sum()-1)<2e-14 and c>0
    return vol,lab,flux,c

def contour(N=15,M=13,A=17.):
    """Fourier-series Bromwich inversion with Euler tail averaging."""
    k=np.arange(N+M+1)
    tail=np.array([math.comb(M,j) for j in range(M+1)])/2**M
    z=A/2+1j*PI*k
    co=np.ones(len(k))
    co[0]=.5
    co[N:]=np.cumsum(tail[::-1])[::-1]
    return z,np.exp(A/2)*(-1.)**k*co/z

def angles(scale,n):
    """A logarithmic angular mesh resolves the narrow TV layer near zero."""
    theta0=min(scale,1.)/40
    s0,s1=np.log(theta0),np.log(PI/2)
    bins=np.linspace(s0,s1,int(np.ceil((s1-s0)/1.6))+1)
    x,w=rule(n)
    t=bins[:-1,None]+np.diff(bins)[:,None]*x
    w1=np.exp(t)*np.diff(bins)[:,None]*w
    th=np.r_[x*theta0,np.exp(t).ravel()]
    wt=np.r_[w*theta0,w1.ravel()]
    assert abs(wt.sum()-PI/2)<1e-11
    return th,wt

def transformed(grid,s,v):
    r"""Solve (-Delta/2 + v + s r)g=v for many complex s, nonnegative v.

    The returned lab-weighted average is s times the Laplace transform of
    E_nu[1-exp(-v U_T)]. Eliminate each shell with a positive-real Schur
    complement. Simultaneously eliminate the output weights to avoid storing
    the paths of the triangular sweep. No subtraction of small deficits.
    """
    mu,nu,flux,_=grid
    s=np.array(s,complex)[None,:]
    v=np.array(v,float)[:,None]
    a=mu[0]*v+nu[0]*s
    b=mu[0]*v
    ell=nu[0]
    val=np.zeros_like(a)
    for i,f in enumerate(flux,1):
        inv=1/(f+a)
        val+=ell*b*inv
        frac=f*inv
        a=mu[i]*v+nu[i]*s+frac*a
        b=mu[i]*v+frac*b
        ell=nu[i]+frac*ell
    val+=ell*b/a
    return val

def deficits(grid,T,v,method):
    z,w=contour(*method)
    terms=(transformed(grid,z/T,v)*w).real
    ans=terms.sum(axis=-1)
    assert np.all(ans>0) and np.all(ans<=1.000002)
    return ans,float(np.max(np.sum(abs(terms),axis=-1)/ans))

def statistics(grid,T,scale,n,method,betas=(.5,1.,2.)):
    r"""Evaluate H, twice Bayes error B and information (equal prior).
    For varied priors the stable formula uses a difference of cosines.
    """
    theta,weights=angles(scale,n)
    lam=SIG/(4*np.sin(theta)**2)
    vec,cond=deficits(grid,T,np.r_[SIG/4,lam],method)
    dH,d=vec[0],vec[1:]
    cot=1/np.tan(theta)
    weak=(2/PI)*(weights@(d-dH))
    dB=dH+weak
    t=np.exp(-PI*cot/2)
    info=(weights*(2*t/(1+t*t)))@d
    vals=dict(H_deficit=dH,B_deficit=dB,weak=weak,information=info,condition=cond)
    for j,beta in enumerate(betas):
        alpha=beta*scale
        assert 0<=alpha<1
        q=np.sqrt(1-alpha**2)
        ell=2*np.arctanh(alpha)
        corr=(2/PI)*np.dot(weights*2*np.sin(ell*cot/4)**2,1-d)
        gain=dB-alpha+alpha**2/(1+q)*(1-dB)+q*corr
        vals['gain'+str(j)]=gain
    return vals


def prior_weak(grid,T,alpha,n,method,cycles=8):
    r"""W_alpha via the Fourier integral of the displaced Bayes threshold.

    Subtract the Hellinger deficit before angular integration. The cosine tail
    at theta=0 is evaluated in half-periods and Euler averaged.
    """
    assert 0<alpha<1
    h=np.arctanh(alpha)
    start=np.arctan(h/PI)
    x,w=rule(n)
    lo,hi=np.log(start),np.log(PI/2)
    bins=np.linspace(lo,hi,int(np.ceil((hi-lo)/1.6))+1)
    a=np.diff(bins)[:,None]
    th=np.exp(bins[:-1,None]+a*x)
    phase=h/np.tan(th)
    wt=th*a*w*np.cos(phase)
    # y=h/tan(theta), dtheta=-h dy/(h^2+y^2)
    k=np.arange(1,2*cycles+1)
    weights=np.array([math.comb(cycles,j) for j in range(cycles+1)])/2**cycles
    tail=np.ones(len(k))
    tail[cycles-1:]=np.cumsum(weights[::-1])[::-1]
    y=PI*(k[:,None]+x)
    ywt=PI*w*np.cos(y)*tail[:,None]*h/(h*h+y*y)
    lam=SIG/4*np.r_[1.,(1/np.sin(th.ravel()))**2,1+(y.ravel()/h)**2]
    vals,_=deficits(grid,T,lam,method)
    return (2/PI)*np.sqrt(1-alpha**2)*(np.r_[wt.ravel(),ywt.ravel()]@(vals[1:]-vals[0]))

def logscale(D,e,T=1.):
    return T*sphere_factor(D)*np.sqrt(2*SIG)/PI*e**(D-1)*np.log(1/e)
def Flog(D,rho):
    return max(min(rho,D-1)-1,0)+(min(rho,1)/2 if D==3 else 0)

def Drare(k,v,lam):
    if lam==0:
        return 0.
    if v==0:
        return k*lam/(k+lam)
    return k*lam/(k+lam)+v*(lam/(k+lam))**2*(-np.expm1(-(k+lam)/v))

def test_algebra():
    """Four independent exact checks of the numerical ingredients."""
    # LDE residual for a nonuniform radial profile, complex Laplace variables.
    D,e=3,.2
    grid=radial(D,e,5,.12)
    mu,nu,fl,_=grid
    ss=np.array([1.,2+8j,4+29j])
    vs=np.array([.07,2,27])
    z=transformed(grid,ss,vs)
    err=0.
    for j,v in enumerate(vs):
        for k,s in enumerate(ss):
            A=np.diag(v*mu+s*nu+np.r_[fl,0]+np.r_[0,fl])-np.diag(fl,1)-np.diag(fl,-1)
            ans=nu@np.linalg.solve(A,v*mu)
            err=max(err,abs(z[j,k]-ans))
    assert err<1.e-8
    # Uniform r=1 gives U_T=T exactly. Compare with the known normal formulas.
    ref=(math.erf(1.),1-np.exp(-1.))
    grid=radial(5,.1,16,1.)
    obs=statistics(grid,1.,.02,14,(22,20,21.))
    normal=lambda x: np.exp(-x*x/2)/np.sqrt(2*PI)
    I=LOG2-quad(lambda x:normal(x)*np.logaddexp(0.,-SIG-np.sqrt(2*SIG)*x),-12,12)[0]
    exact=max(abs(obs['B_deficit']-ref[0]),abs(obs['H_deficit']-ref[1]),
              abs(obs['information']-I))
    assert exact<2.e-7
    # Compare shifted error integral against direct normal CDF at varied priors.
    e2=0.
    for alpha in (.001,.1,.5,.9):
        h=2*np.arctanh(alpha)
        plus=.5*erfc((SIG+h)/(2*np.sqrt(SIG)))
        minus=.5*erfc((SIG-h)/(2*np.sqrt(SIG)))
        gain=1-alpha-((1+alpha)*plus+(1-alpha)*minus)
        target=gain-(1-alpha)*ref[1]
        e2=max(e2,abs(prior_weak(grid,1.,alpha,14,(22,20,21.),12)-target))
    assert e2<1.e-7
    # Check rare-measure normalization and transforms against direct integration.
    e3=0.
    for gamma in (0,.15,.5,.86,1.):
        k=gamma/2
        v=1-gamma
        end=1/v if v else np.inf
        def integrate(fun):
            val=quad(lambda t:fun(t)*np.exp(-k*t)*(k*k*(1-v*t)+2*k*v),0,end)[0]
            return val+(v*np.exp(-k/v)*fun(end) if v else 0)
        e3=max(e3,abs(integrate(lambda t:1)-k-v),abs(integrate(lambda t:t)-1))
        for w in (.002,.1,1,10):
            e3=max(e3,abs(integrate(lambda t:1-np.exp(-w*t))-Drare(k,v,w)))
    assert e3<1.e-9
    print("independent checks, direct matrix, uniform clock, shifted gain, rare measure:",
          *(f"{x:.3g}" for x in (err,exact,e2,e3)))

LOW=(32,9,(15,13,17.))
HIGH=(64,14,(20,18,20.))
LARGE=(100,18,(25,21,22.))


def save(name,rows):
    with open(BASE/name,'w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

def check_metrics():
    out=[]; shifts=[]
    for D in (3,5,6):
        es=[.1,.03,.01,.003,.001,.0003,.0001]
        if D==3:
            es+=[1.e-5,1.e-6,1.e-7]
        for e in es:
            delta=((D-2)*sphere_factor(D)*e**(D-2))**2
            s=e**((D+1)/2)
            records=[]
            for n,r,m in (LOW,HIGH):
                grid=radial(D,e,n,delta)
                obs=statistics(grid,1.,s,r,m)
                records.append((grid[-1],obs))
            c,w=records[-1]
            c1,q=records[0]
            p=delta+c/2
            target=logscale(D,e)*Flog(D,np.inf) if D==3 else s*K(D,0.)
            change=max(abs(q[k]/w[k]-1) for k in ('H_deficit','B_deficit','weak','information'))
            assert change<.003 and w['information']>0
            out.append(dict(D=D,epsilon=e,delta=delta,c=c,scaled_signal=p,
                            H_deficit=w['H_deficit'],B_deficit=w['B_deficit'],
                            info_nats=w['information'],H_ratio=w['H_deficit']/p,
                            information_ratio=w['information']/(LOG2*p),
                            gain_ratio=w['B_deficit']/w['H_deficit'],
                            H_minus_B=w['weak'],weak_prediction=target,
                            weak_ratio=w['weak']/target,grid_shift=change,
                            c_shift=abs(c/c1-1),condition=w['condition']))
            if (D==3 and e in (.001,1.e-5,1.e-7)) or (D==6 and e in (.03,.003,.0003)):
                ids=(np.arange(.2,2.41,.2) if D==3 else np.arange(0,4.1,.4))
                for x in ids:
                    alpha=e**x if D==3 else x*s
                    norm=logscale(D,e) if D==3 else s
                    vals=[]
                    for n,r,m in (LOW,HIGH):
                        gg=radial(D,e,n,delta)
                        yy=(prior_weak(gg,1.,alpha,r,m,8 if n==32 else 12) if alpha>0
                            else (q if n==32 else w)['weak'])
                        vals.append(yy/norm)
                    pred=Flog(D,x) if D==3 else K(D,x)
                    shifts.append(dict(D=D,epsilon=e,alpha=alpha,scaled_bias=x,
                                     W_scaled=vals[1],prediction=pred,
                                     shift=abs(vals[1]-vals[0])))
            if e==es[-1]:
                print('metric check',D,e,'ratio H, information, weak, gain/H:',
                    *(f"{out[-1][f]:.8g}" for f in ('H_ratio','information_ratio','weak_ratio','gain_ratio')))
    print("max metric refinement",max(row["grid_shift"] for row in out),
          "max prior change",max(row['shift'] for row in shifts))
    assert max(z['shift'] for z in shifts)<.004
    save("metrics.csv",out)
    save("priors.csv",shifts)
    return out,shifts

def product(grid,T,scale,n,na,method):
    th,wt=angles(scale,na)
    z,_=deficits(grid,T,np.r_[SIG/4,SIG/(4*np.sin(th)**2)],method)
    surv=np.exp(n*np.log1p(-np.minimum(z,1.-1.e-15)))
    q=np.exp(-(PI/2)/np.tan(th))
    return (surv[0],(2/PI)*(wt@surv[1:]),(wt*(2*q/(1+q*q)))@(1-surv[1:]))

def pressure(grid,z=None):
    """Principal eigenvalue divided by c, from positive definiteness.

    z=None for the interior tilt s=1/2. Otherwise xi=c*z/sigma.
    On the product all angular ground states are constant by positivity.
    """
    mu,nu,fl,c=grid
    v=SIG/4 if z is None else -c*z*(1+c*z/SIG)
    def pd(t):
        diag=v*mu+c*t*nu
        d=diag[0]
        for i,f in enumerate(fl,1):
            if f+d<=0:
                return False
            d=diag[i]+f*d/(f+d)
        return d>0
    lo,hi=-10.,100.
    assert not pd(lo) and pd(hi)
    for _ in range(50):
        mid=.5*(lo+hi)
        if pd(mid): hi=mid
        else: lo=mid
    return .5*(lo+hi)

def check_crossover():
    profiles=[]; pressure_data=[]; tilts=[]
    D=5
    for e in (.04,.01,.002):
        floor=((D-2)*sphere_factor(D)*e**(D-2))**2
        for t in (.25,.5,1.,1.5,2.,2.5,3.,4.,5.,6.,8.):
            for p in sorted({1.,.5,min(1.,2/t)}):
                vals=[]
                for n,r,m in (LOW,HIGH):
                    g=radial(D,e,n,1.-p*(1.-floor) if p!=1 else floor)
                    T=t/g[-1]
                    ans=statistics(g,T,np.sqrt(T*e**(D+1)),r,m,betas=())
                    vals.append(np.array([1-ans["H_deficit"],1-ans["B_deficit"],
                                1-ans["information"]/LOG2]))
                shift=max(abs(vals[0]-vals[1]))
                profiles.append(dict(epsilon=e,t=t,p=p,c=g[-1],
                     H=vals[1][0],B=vals[1][1],unresolved_info=vals[1][2],
                     prediction=p*np.exp(-p*t/2),shift=shift))
        for n,r,m in (LOW,HIGH):
            g=radial(D,e,n,floor)
            c=g[-1]
            lam=np.r_[np.logspace(-3,2,21),SIG/(4*c)]
            vals,cond=deficits(g,2./c,c*lam,m)
            if n==32:
                vv=vals
            else:
                for x,w,y in zip(lam,vals,vv):
                    tilts.append(dict(epsilon=e,lambda_eff=x,tilted_moment=1-w,
                           prediction=np.exp(-2*x/(1+2*x)),shift=abs(w-y)))
        for z in [None,-3.,-1.,-.5,-.2,.1,.2,.3,.35,.4,.42]:
            raw=[pressure(radial(D,e,n,floor),z) for n in (32,64)]
            pressure_data.append(dict(epsilon=e,z='interior' if z is None else z,
                  growth=raw[1],prediction=-.5 if z is None else z/(1.-2*z),
                  shift=abs(raw[1]-raw[0])))
    sh=[max(r['shift'] for r in rows) for rows in (profiles,tilts,pressure_data)]
    print('max refinement for envelope, tilts and pressure',*sh)
    assert sh[0]<.003 and sh[1]<.003 and sh[2]<.02
    save("envelope.csv",profiles);save("pressure.csv",pressure_data);save("tilts.csv",tilts)
    return profiles,pressure_data,tilts


def check_restarts():
    ro=[]; rays=[]
    D=5; tau=2.
    for e in (.03,.008,.002):
        ce=(D-2)*sphere_factor(D)*e**(D-2)
        for x in (0.,.05,.2,.35,.5,.65,.8,.95,1.):
            # x is a nominal gamma. The exact gamma is computed from the grid.
            delta=ce**.5 if x==0 else (ce*(1-x)/x if x<1. else ce**2)
            allvals=[]
            for n,r,m in (LOW,HIGH):
                g=radial(D,e,n,delta)
                c=g[-1]
                a=delta+c
                nobs=round(tau/a)
                H,B,I=product(g,1.,e**((D+1)/2),nobs,r,m)
                obs=statistics(g,nobs,np.sqrt(nobs*e**(D+1)),r,m,betas=())
                vals=np.array([H,B,I/LOG2,1-obs['H_deficit'],1-obs['B_deficit'],
                               obs['information']/LOG2])
                allvals.append(vals)
            gam=c/a
            ro.append(dict(epsilon=e,nominal=x,gamma=gam,delta=delta,c=c,
                        count=nobs,scaled_budget=nobs*a,H_repeated=H,B_repeated=B,
                        I_repeated=I/LOG2,H_long=vals[3],B_long=vals[4],I_long=vals[5],
                        repeated_prediction=np.exp(-tau*(1-x/2)),
                        long_prediction=np.exp(-tau*x/2),
                        shift=max(abs(allvals[1]-allvals[0]))))
            lam=np.geomspace(.005,50,21)
            # Positive Laplace arguments for the original clock. For finite
            # parameters not all of these need correspond to real S tilts.
            vec,cond=deficits(g,1.,a*lam,m)
            k=gam/2;v=1-gam
            for j,y in enumerate(lam):
                rays.append(dict(epsilon=e,nominal=x,gamma=gam,lambda_eff=y,
                            scaled_deficit=vec[j]/a,finite_gamma_prediction=Drare(k,v,y),
                            prediction=Drare(x/2,1-x,y)))
    gap=max(w['shift'] for w in ro)
    print('maximum refinement at restart',gap)
    assert gap<.003
    save("restart.csv",ro);save("rare.csv",rays)
    return ro,rays


def check_thickness():
    """Change thickness at fixed D to check both prior laws independently."""
    series=[]
    for D,zeta in [(4,2.),(4,2.5),(4,.5),(5,3.)]:
        eps=[.01,.001,.0001,1.e-5] if D==4 and zeta<=2 else [.01,.001,.0001]
        for e in eps:
            c0=(D-2)*sphere_factor(D)*e**(D-2)
            q=e**((D+zeta)/2)
            thin=zeta>=D-2
            pred=logscale(D,e)*Flog(D,np.inf) if thin else q*K(D,0.)
            norm=logscale(D,e) if thin else q
            alpha=e**(D/2) if thin else q
            target=Flog(D,D/2) if thin else K(D,1.)
            ratios=[]; shifted=[]
            for n,m,M in (LOW,HIGH):
                g=radial(D,e,n,c0*c0,zeta=zeta)
                obs=statistics(g,1.,q,m,M,betas=())
                ratios.append(obs['weak']/pred)
                shifted.append(prior_weak(g,1.,alpha,m,M)/norm)
            assert abs(ratios[1]-ratios[0])<.001
            assert abs(shifted[1]-shifted[0])<.001
            series.append(dict(D=D,zeta=zeta,epsilon=e,W0_ratio=ratios[1],alpha=alpha,
                             W_scaled=shifted[1],prediction=target,
                             W0_shift=abs(ratios[1]-ratios[0]),
                             prior_shift=abs(shifted[1]-shifted[0])))
    save('thickness.csv',series)
    print("maximum refinement, varying thickness",
          max(max(r['W0_shift'],r['prior_shift']) for r in series))


INK="#17394f";TEAL="#00756d";CORAL="#c0432f";GOLD="#a26516";SKY="#4879a9"
mpl.rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'dejavusans',
    'font.size':8,'axes.labelsize':8,'axes.titlesize':8.5,'legend.fontsize':7.,
    'xtick.labelsize':7.,'ytick.labelsize':7.,'axes.edgecolor':INK,'axes.labelcolor':INK,
    'text.color':INK,'xtick.color':INK,'ytick.color':INK,'axes.linewidth':.7,
    'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.5,
    'axes.spines.top':False,'axes.spines.right':False,
    'pdf.fonttype':42,'ps.fonttype':42,'lines.linewidth':1.35})
def plot_setup(ax,title):
    ax.set_title(title,loc="left",fontweight='bold',pad=5)
    ax.tick_params(which='both',direction='out',length=2.7)
    ax.grid(axis="y",linewidth=.55,alpha=.25,zorder=-10)
    ax.set_axisbelow(True)
def dots(ax,x,y,color,sym="o",label=None,size=3.7):
    ax.plot(x,y,sym,markersize=size,mew=.95,mfc='white',mec=color,
            label=label,clip_on=False,zorder=8)
def xy(rows,k,v):
    return np.array([[r[k],r[v]] for r in rows]).T
def label(ax,corner='best',**kw):
    ax.legend(loc=corner,borderaxespad=.18,labelspacing=.27,
              handlelength=1.45,frameon=False,**kw)
def output(fig,name):
    fig.savefig(BASE/name,metadata={"CreationDate":None,"ModDate":None,"Creator":"Stationary diffusion verification"})
    plt.close(fig)

def plots(mets,priors,env,pg,til,rest,rays):
    fig,axs=plt.subplots(1,3,figsize=(7.08,2.18))
    fig.subplots_adjust(left=.074,right=.984,bottom=.217,top=.862,wspace=.47)
    ax=axs[0];plot_setup(ax,"(a)   Tilted record")
    x=np.geomspace(.001,100,400)
    ax.axhline(np.exp(-1),ls='--',color=SKY,lw=.85)
    ax.semilogx(x,np.exp(-2*x/(1+2*x)),color=TEAL)
    sub=[r for r in til if r['epsilon']==.002 and r['lambda_eff']<101]
    dots(ax,*xy(sub[::2],'lambda_eff','tilted_moment'),TEAL)
    ax.set(xlabel=r'$\lambda=\sigma s(1-s)/c$',ylabel=r'$\langle e^{-sS_T}\rangle$',
           xlim=(.001,100),ylim=(.25,1.03),xticks=[.001,.1,10],yticks=[.4,.6,.8,1.])
    ax.text(.95,.84,r'$cT=2$',transform=ax.transAxes,ha='right')
    ax.text(.04,.065,r'$e^{-1}$',transform=ax.transAxes,color=SKY)
    ax=axs[1];plot_setup(ax,"(b)   Slow fraction")
    x=np.linspace(.001,8,500)
    ax.plot(x,np.exp(-x/2),color=TEAL,label=r'$p=1$')
    ax.plot(x,.5*np.exp(-x/4),color=CORAL,label=r'$p=1/2$')
    xmax=np.maximum(x,2)
    ax.plot(x[x>=2],2/(np.e*xmax[x>=2]),'--',color=INK,label='ceiling')
    for p,color,sym in [(1.,TEAL,"o"),(.5,CORAL,'s')]:
        rows=[r for r in env if r['p']==p and r['epsilon']==.002]
        dots(ax,*xy(rows,'t','B'),color,sym)
    rows=[r for r in env if r['epsilon']==.002 and r['t']>2 and r['p']==2/r['t']]
    dots(ax,*xy(rows,'t','B'),INK,'^')
    ax.set(xlabel=r'$t=cT$',ylabel='Overlap',xlim=(0,8),ylim=(0,1.02),
           xticks=[0,2,4,6,8],yticks=[0,.25,.5,.75,1.])
    label(ax,'upper right')
    ax=axs[2];plot_setup(ax,"(c)   Fixed time budget")
    x=np.linspace(0,1,200)
    ax.plot(x,np.exp(-x),color=TEAL,label="Continuous")
    ax.plot(x,np.exp(-2+x),color=CORAL,label="Independent")
    rows=[r for r in rest if r['epsilon']==.002]
    dots(ax,*xy(rows,'gamma','B_long'),TEAL)
    dots(ax,*xy(rows,'gamma','B_repeated'),CORAL,"s")
    ax.set(xlabel=r'$\gamma=cT/(\delta+cT)$',ylabel='Overlap',
           xlim=(0,1.),ylim=(.02,1.035),xticks=[0,.5,1],yticks=[.2,.4,.6,.8,1])
    label(ax,'upper right')
    output(fig,'records.pdf')

    fig,axs=plt.subplots(1,3,figsize=(7.08,2.24))
    fig.subplots_adjust(left=.073,right=.982,bottom=.222,top=.86,wspace=.49)
    ax=axs[0];plot_setup(ax,"(a)   Equal priors")
    x=np.geomspace(10,1.e4,100)
    for D,color,sym in [(6,CORAL,"o"),(5,TEAL,"s"),(3,SKY,"^")]:
        c=(D-2)*sphere_factor(D)*x**(2-D)
        pred=(K(D,0)*x**(-(D+1)/2) if D>3 else
              1.5*sphere_factor(3)*np.sqrt(2*SIG)/PI*x**(-2)*np.log(x))
        ax.loglog(x,1+2*pred/c,color=color,lw=1.2)
        rows=[r for r in mets if r['D']==D and r['epsilon']>=.0001]
        xx,yy=xy(rows,'epsilon','gain_ratio')
        dots(ax,1/xx,yy,color,sym,label=r'$D='+str(D)+'$')
    ax.set(xlabel=r'$1/\varepsilon$',ylabel=r'$(1-B_T)/(1-H_T)$',
           xlim=(10,1.e4),ylim=(.75,115),xticks=[10,100,1.e3,1.e4])
    label(ax,'upper left')
    ax=axs[1];plot_setup(ax,"(b)   Local displacement")
    x=np.linspace(0,4,150)
    ax.plot(x,[K(6,z) for z in x],color=TEAL)
    rows=[r for r in priors if r['D']==6 and r['epsilon']==.0003]
    dots(ax,*xy(rows,'scaled_bias','W_scaled'),TEAL)
    ax.set(xlabel=r'Prior bias $\alpha/\sqrt{u_*}$',ylabel=r'$W_\alpha/\sqrt{u_*}$',
           xlim=(0,4),ylim=(0,1.52),xticks=range(5),yticks=[0,.5,1.,1.5])
    ax.text(.95,.84,r'$D=6$',transform=ax.transAxes,ha='right')
    ax=axs[2];plot_setup(ax,"(c)   First visits")
    x=np.linspace(0,2.4,241)
    ax.plot(x,[Flog(3,y) for y in x],color=INK,lw=1.25,label=r'$F_3$')
    for e,col,marker,lab in [(.001,SKY,'s',r'$10^{-3}$'),(1.e-7,CORAL,'o',r'$10^{-7}$')]:
        rows=[r for r in priors if r['D']==3 and r['epsilon']==e]
        dots(ax,*xy(rows,'scaled_bias','W_scaled'),col,marker,label=lab)
    ax.set(xlabel=r'$\rho=\log\alpha/\log\varepsilon$',ylabel=r'$W_\alpha/N_3$',
           xlim=(0,2.4),ylim=(0,1.68),xticks=[0,1,2],yticks=[0,.5,1.,1.5])
    label(ax,'upper left')
    output(fig,'priors.pdf')


    fig,axs=plt.subplots(2,2,figsize=(6.25,4.55))
    fig.subplots_adjust(left=.102,right=.978,bottom=.11,top=.936,wspace=.35,hspace=.52)
    ax=axs[0,0];plot_setup(ax,"(a)   Growth on the scale c")
    z=np.linspace(-1,.42,300)
    ax.plot(z,z/(1.-2*z),color=TEAL)
    ax.axhline(-.5,color=INK,lw=.8,ls='--')
    rows=[r for r in pg if r['epsilon']==.002 and r["z"]!="interior" and r["z"]>=-1]
    dots(ax,*xy(rows,'z','growth'),TEAL)
    ax.set(xlabel=r'$z$',ylabel=r'$\Lambda_r(c z/\sigma)/c$',xlim=(-1,.45),
           ylim=(-.64,2.9),xticks=[-1,-.5,0,.4],yticks=[-.5,0,1,2])
    ax=axs[0,1];plot_setup(ax,"(b)   Short-record clock")
    for g,col,m in [(0.,SKY,"^"),(.5,TEAL,"s"),(1.,CORAL,"o")]:
        rows=[r for r in rays if r['epsilon']==.002 and r['nominal']==g]
        x=np.geomspace(.005,50,300)
        ax.semilogx(x,[Drare(g/2,1-g,y) for y in x],color=col,
                    label=r'$\gamma='+format(g,'g')+'$')
        dots(ax,*xy(rows[::2],'lambda_eff','scaled_deficit'),col,m)
    ax.set(xlabel=r'$\lambda$',ylabel=r'$(1-\langle e^{-\lambda a U_T}\rangle)/d_T$',
           xlim=(.005,50),ylim=(0,1.06),yticks=[0,.25,.5,.75,1.])
    label(ax,'upper left')
    ax=axs[1,0];plot_setup(ax,"(c)   Equal-prior information")
    for D,col,m in [(3,SKY,'^'),(5,TEAL,'s'),(6,CORAL,'o')]:
        rows=[r for r in mets if r['D']==D and r["epsilon"]>=.0001]
        x,y=xy(rows,'epsilon','information_ratio')
        ax.semilogx(1/x,y-1,color=col,label=r'$D='+str(D)+'$')
        dots(ax,1/x,y-1,col,m)
    ax.set(xlabel=r'$1/\varepsilon$',ylabel=r'$I_{1/2}/[(\delta+cT/2)\log 2]-1$',
           xlim=(10,1.e4),yscale='log',ylim=(2.e-5,.5),xticks=[10,100,1.e3,1.e4])
    label(ax,'upper right')
    ax=axs[1,1];plot_setup(ax,"(d)   Logarithmic correction")
    rows=[r for r in mets if r["D"]==3]
    x,y=xy(rows,'epsilon','weak_ratio')
    ax.plot(1/np.log(1/x),y,lw=1.05,color=CORAL)
    dots(ax,1/np.log(1/x),y,CORAL)
    ax.axhline(1,color=INK,ls='--',lw=.85)
    ax.set(xlabel=r'$1/\log(1/\varepsilon)$',ylabel=r'$(H_T-B_T)/(1.5 N_3)$',
        xlim=(0,.46),ylim=(.985,1.24),xticks=[0,.1,.2,.3,.4])
    output(fig,'checks.pdf')

if __name__=="__main__":
    test_algebra()
    check_thickness()
    ms,pr=check_metrics()
    env,pg,til=check_crossover()
    rest,rays=check_restarts()
    plots(ms,pr,env,pg,til,rest,rays)
    print("Completed stationary diffusion verification with one CPU thread.")
