"""Reproduce The cost of silence in a time-reversible sensor. CPU only.

Use python sensor.py --all. Outputs go beside this file.
The rational interval proof requires only the Python standard library.
"""
import os
for key in ("MKL_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
os.environ["JAX_PLATFORMS"] = "cpu"
import argparse
from fractions import Fraction as F
from pathlib import Path
import csv

OUT = Path(__file__).resolve().parent


def certificate():
    # For chi<=1/4 the analytic upper bound is 1/1536.
    high = F(1,1536)
    for i in range(32,128):
        p,q = F(i,128), F(i+1,128)
        z = q/(2+q)
        w = z+z**3/(3*(1-z**2))
        d = sum(p**(2*j+1)/(2*j+1) for j in range(11))
        if 500*w**3 >= 12*d:
            raise ArithmeticError(i)
        high = max(high,w**3/(12*d))
    print("96 exact rational comparisons passed. Max of certified upper bounds = %.12f" % float(high))


def sensor(x,eta):
    # x=f/(2 gamma), all the following costs in units of gamma.
    chi=eta*np.sqrt(np.maximum(0,1-(1-eta**2)*x*x))
    d=x*chi/(1+x)
    g=1+(eta*x)**2/(1+x)
    mu=x*(1-eta**2*x/(1+x))
    U=2*d*np.arctanh(chi)
    V=2*d*np.arctanh(d/mu)
    C=d*d/(g+np.sqrt(g*g-d*d))
    L=V+4*C
    physical=2*x/(1+x)*eta*np.arctanh(eta)
    return mu,d,g,V,L,U,physical


def gap(chi,x=1):
    r=2*chi/(2+x+1/x+np.sqrt((x-1/x)**2+4*chi**2))
    w=np.arctanh(r)
    return (w-2*np.tanh(w/2))/np.arctanh(chi)


def write_rows(name,columns,rows):
    with (OUT/name).open("w",encoding="utf-8",newline="") as f:
        obj=csv.writer(f)
        obj.writerow(columns)
        obj.writerows(rows)


def generate():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from scipy.optimize import minimize_scalar
    fit=minimize_scalar(lambda c:-gap(c),bounds=(1e-3,.99999999),
                        method="bounded",options={"xatol":1e-13})
    print("Numerical envelope maximum %.10f%% at chi=%.9f, x=1 and eta=%.9f"
          % (-100*fit.fun,fit.x,np.sqrt(fit.x)))
    _,_,_,V,L,U,physical=sensor(.5,.5)
    print("eta=1/2 and f=gamma, V=%.10f L=%.10f U=%.10f physical=%.10f"
          % (V,L,U,physical))
    ratios=np.linspace(.005,1.075,215)
    rows=[]
    for eta in [.1,.25,.5,.75,.9,.99]:
        for q in ratios:
            x=q/np.sqrt(1-eta**2)
            rows.append((eta,q,x,*sensor(x,eta)))
    write_rows("sensor_cost.csv",["eta","f_over_f0","x","mu","delta","g","V","L","U","physical"],rows)
    navy="#14384f";teal="#00796e";red="#bf4e36";gray="#657986";sand="#c48d2d"
    plt.rcParams.update({
        "font.size":10,"font.family":"DejaVu Sans","axes.labelcolor":navy,
        "text.color":navy,"axes.edgecolor":"#9aabb5","xtick.color":gray,"ytick.color":gray,
        "pdf.fonttype":42,"mathtext.fontset":"dejavusans"})
    fig,(a,b)=plt.subplots(1,2,figsize=(8.7,3.4),layout="constrained")
    for i,ax in enumerate([a,b]):
        ax.spines[['top','right']].set_visible(False)
        ax.grid(True,axis="y",alpha=.2)
        ax.text(.0,1.055,["(a)  Cost of hidden jumps","(b)  Remaining inference gap"][i],
                transform=ax.transAxes,fontsize=11,weight="bold")
    eta=.5
    x=ratios/np.sqrt(1-eta**2)
    _,_,_,v,l,u,physical=sensor(x,eta)
    a.fill_between(ratios,v,l,color="#d5efe9")
    a.plot(ratios,physical,ls="--",lw=1.8,color=gray,label="Physical sensor")
    a.plot(ratios,u,lw=2.2,color=navy,label=r"Attainable $U$")
    a.plot(ratios,l,ls="none",marker='o',markevery=12,ms=3.5,mfc="white",mec=teal,label=r"New bound $L$")
    a.plot(ratios,v,lw=1.7,color=red,label=r"Visible cost $V$")
    a.axvline(1,color=gray,lw=.9,ls=":")
    a.set(xlabel=r"Sampling frequency $f/f_0$",ylabel=r"Entropy production / $\gamma$",
          xlim=(0,1.08),ylim=(0,.32))
    a.legend(loc="upper left",frameon=False,fontsize=8.3,handlelength=1.7)
    c=np.linspace(.00001,.99999999,1500)
    for x,col in [(1,navy),(1.5,teal),(2.5,sand),(4,gray)]:
        b.plot(np.r_[c,1.],np.r_[100*gap(c,x),0.],color=col,lw=2.1 if x==1 else 1.7,label=rf"$x={x:g}$")
    b.axhline(.2,color=red,ls="--",lw=1.3)
    b.scatter([fit.x],[-100*fit.fun],s=24,color=red,zorder=5)
    b.set(xlabel=r"Sensor parameter $\chi$",ylabel=r"$100\,(U-L)/U$  (%)",
          xlim=(0,1),ylim=(0,.211),yticks=[0,.05,.1,.15,.2])
    b.legend(loc="upper left",bbox_to_anchor=(.0,.91),frameon=False,fontsize=8.4,ncol=2,handlelength=1.5,
             columnspacing=1)
    for ext in ["pdf","png"]:
        fig.savefig(OUT/f"silence.{ext}",dpi=220,bbox_inches='tight')
    plt.close(fig)

def test_networks():
    from scipy.linalg import expm
    rng=np.random.default_rng(27122026)
    ntests=0; models=0; positive=0
    for n in [4,5,7,9,12]:
        for _ in range(60):
            support=np.triu(rng.random((n,n))<.27,1)
            support[np.arange(n-1),np.arange(1,n)]=True
            support=support|support.T
            rates=np.exp(rng.normal(0,.82,(n,n)))*support
            Q=rates-np.diag(rates.sum(axis=1))
            pi=np.linalg.solve(Q.T+np.ones((n,n)),np.ones(n))
            assert np.min(pi)>0 and np.max(np.abs(pi@Q))<1e-10
            vis=np.triu(rng.random((n,n))<.4,1)
            vis[0,1]=True
            vis[1,2]=False
            vis=(vis|vis.T)&support
            M=rates*vis
            T=Q-M
            Fij=pi[:,None]*rates
            def stat(mask):
                lo=Fij[mask];hi=Fij.T[mask]
                a=lo.sum(); c=np.sqrt(lo*hi).sum(); sigma=lo@np.log(lo/hi)
                r=np.sqrt(np.maximum(0,1-(c/a)**2))
                assert sigma+1e-10>=2*a*r*np.arctanh(r)
                assert sigma+1e-10>=4*(a-c)
                return a,c,sigma
            mu,cv,sv=stat(vis)
            ah,ch,sh=stat(support&~vis)
            one=np.ones(n)
            s=np.sqrt(pi@T@T@one)
            assert s+1e-10 >= cv
            delta=np.sqrt(max(0,mu*mu-s*s))
            assert sv+1e-10>=2*delta*np.arctanh(delta/mu)
            for t in (.03,.5,2.):
                for z in (0.,.3,1.,1.6):
                    left=np.log(pi@expm(t*(T+z*M))@one)/t
                    assert left+2e-10>=-(ah-ch)-mu+z*cv
                    if z==0:
                        assert sh+1e-10>=4*(-left-mu)
                        positive+=int(-left-mu>1e-8)
                    ntests+=1
            models+=1
    print("Random finite networks:",models,"models,",ntests,
          "finite-time tilted checks, positive hidden certificates:",positive)


def test_models():
    from scipy.linalg import expm
    rng=np.random.default_rng(84819)
    worst=0.
    def representation(a,b,c,d):
        h=(a+b+c+d)/2
        pi=np.array([b+d,a+c])/(2*h)
        T=np.array([[-a-c,a],[b,-b-d]])
        M=np.array([[0,c],[d,0]])
        return pi,T,M
    def density(rep,times):
        pi,T,M=rep
        row=pi@expm(times[0]*T)
        for dt in times[1:]:
            row=row@M@expm(dt*T)
        return row.sum()
    for _ in range(240):
        eta=rng.uniform(.07,.997)
        x=rng.uniform(.04,.995)/np.sqrt(1-eta**2)
        mu,d,g,V,L,U,_=sensor(x,eta)
        a,b,c,e=g+d,g-d,mu-d,mu+d
        rep=representation(1.,1.,x*(1-eta),x*(1+eta))
        rep0=representation(a,b,c,e)
        times=rng.uniform(0,.8,rng.integers(2,11))
        first=density(rep,times)
        for q in [density(rep0,times),density(rep,times[::-1])]:
            err=abs(first-q)/first
            worst=max(err,worst)
            assert err<2e-12
        cost=.5*((a-b)*np.log(a/b)+(e-c)*np.log(e/c))
        assert abs(cost-U)<2e-12 and L<=U+1e-14
        pi,T,M=rep0
        rhs=2*d*d*(mu+g)-mu*c*e
        assert abs(pi@np.linalg.matrix_power(T,3)@np.ones(2)-rhs)<2e-11
        t=5/np.sqrt(g*g-d*d)
        Ct=-np.log(density(rep,[t]))/t-mu
        assert .9*(L-V)-2e-12<=4*Ct<=L-V+2e-12
    print("240 random interval densities against reversing and equivalent sensors, worst relative error %.2e"%worst)


def limits():
    import mpmath as mp
    mp.mp.dps=65
    eta=mp.mpf(".5");x0=1/mp.sqrt(1-eta**2)
    slope=2*eta**2/(1+x0)
    a=mp.atanh(eta)
    def calc(x):
        d=x*eta*mp.sqrt(1-(x/x0)**2)/(1+x)
        g=1+(eta*x)**2/(1+x)
        mu=1+x-g
        V=2*d*mp.atanh(d/mu)
        L=V+4*d*d/(g+mp.sqrt(g*g-d*d))
        U=V+2*d*mp.atanh(d/g)
        return L,U
    print("Matching slope predicted %.12f"%slope)
    print("eps, L/slope/df, U/slope/df, low-f gap/x^4, expected gap/x^4")
    for k in [2,4,6,8,10]:
        eps=mp.mpf(10)**(-k)
        L,U=calc(x0-eps)
        l,u=calc(eps)
        series=2*(eta*a*(eps-eps**2)+(eta*(1+eta**2)*a-eta**2)*eps**3/2)
        assert abs(l-series)<eps**4 and abs(u-series)<eps**4
        print("%.0e %.12f %.12f %.12f %.12f" %
              (eps,L/(slope*2*eps),U/(slope*2*eps),(u-l)/eps**4,eta**4/6))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all",action="store_true",help="also verify networks, limits and plot the panels")
    args=parser.parse_args()
    certificate()
    if args.all:
        import numpy as np
        test_networks()
        test_models()
        limits()
        generate()
