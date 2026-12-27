"""Numerical and algebraic checks for Which hidden motors can disappear under time reversal?

Run python fibers.py --all beside invisible.py. The latter provides only the
independent spatial-grid solver. No GPU. Local files are generated beside this script.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
os.environ["JAX_PLATFORMS"]="cpu"
from pathlib import Path
import argparse,csv
import numpy as np
import sympy as sp
from scipy.linalg import expm
from scipy.integrate import quad_vec

OUT=Path(__file__).resolve().parent


def matrix(A,B,u,w):
    return [[-A,A*u,A*(1-u),0],[B*w,-B,0,B*(1-w)],
            [B*(1-w),0,-B,B*w],[0,A*(1-u),A*u,-A]]


def form(A,B,u,eps):
    z=A*B*(u**2+(1-u)**2)/(2*eps**2)
    x=A*u/eps
    y=A*(1-u)/eps
    m=A/B
    return [[1,x,y,z],[x,m*z,m,y],[y,m,m*z,x],[z,y,x,1]]


def symbolic():
    A,B,u,w,k=sp.symbols("A B u w k",positive=True)
    Q=sp.Matrix(matrix(A,B,u,w))
    N=sp.diag(0,1,1,2)
    P=sp.Matrix(4,4,lambda i,j:Q[i,j] if i>j else 0)
    M=sp.Matrix(4,4,lambda i,j:Q[i,j] if i<j else 0)
    def ad(X,Y):
        return X*Y-Y*X
    def ad3(X,Y):
        return ad(X,ad(X,ad(X,Y)))
    def zero(X):
        assert all(sp.cancel(s)==0 for s in X)
    zero(ad3(P,M))
    zero(ad3(M,P))
    zero(ad3(P+k*N,M-k*N)-k**2*ad(P+k*N,M-k*N)-ad3(P,M))
    H=sp.Matrix(form(A,B,u,k))
    for Y in (P+k*N,M-k*N):
        Y=Y.subs({w:1-u})
        zero(H*Y-Y.T*H)
    H2=H.copy()
    z=A*B*(2*u*(1-u))/(2*k**2)
    H2[0,3]=H2[3,0]=z
    H2[1,1]=H2[2,2]=A/B
    H2[1,2]=H2[2,1]=z*A/B
    for Y in (P+k*N,M-k*N):
        Y=Y.subs({w:u})
        zero(H2*Y-Y.T*H2)
    t=sp.Symbol("t",positive=True)
    E=sp.diag(1/t,1,1,t)
    for h,p in ((H,2*u*(1-u)),(H2,1-2*u*(1-u))):
        scalar=sum(E*h*E)
        expected=t**2+t**(-2)+2*A*(t+1/t)/k+2*A/B+(1+A/B)*A*B*(1-p)/k**2
        assert sp.cancel(scalar-expected)==0
    print("Both branches of the histogram formula verified symbolically")
    d=sp.factor(H.det())
    print("Cubic relations and real pairing identities verified symbolically")
    print("det(H), k=kappa/2:",d)
    pi=sp.Matrix([[B,A,A,B]])/(2*(A+B))
    zero(pi*Q)
    print("4-state stationary law verified")


class RunPause:
    def __init__(self,p=.2,A=1.,nu=1.,D=1.,kappa=1.,mismatch=0.):
        self.n=3
        self.nu=nu
        self.D=D
        self.kappa=kappa
        self.z=kappa*D/nu**2
        self.u=np.array([-2*nu,0.,0.,2*nu])
        self.A=A
        self.B=A+nu**2/D+mismatch
        B=self.B
        self.p=p
        s=np.sqrt(1-2*p)
        self.d=s
        self.q=(1+s)/2
        self.Q=np.array(matrix(A,B,self.q,1-self.q))
        self.H=np.array(form(A,B,self.q,kappa/2))
        self.pi=np.array([B,A,A,B])/(2*(A+B))
        self.J=A*B/(A+B)
        self.jump=4*self.J*s*np.arctanh(s)

    def force(self,x):
        return -self.kappa*self.D/self.nu*np.sinh(self.nu*x/self.D)

    def kernel(self,x):
        y=self.nu*x/self.D
        e=np.array([np.exp(-y),1,1,np.exp(y)])
        return np.exp(-self.z*np.cosh(y))*self.H*e[:,None]*e[None,:]

    def observables(self):
        u=self.u
        def integrand(x):
            K=self.kernel(x)
            p=K.sum(1)
            f=self.force(x); fp=-self.kappa*np.cosh(self.nu*x/self.D)
            drift=f+u
            fpp=f*(self.nu/self.D)**2
            mech=p@(u*drift)/self.D
            Cpp=x*(p@(self.D*fpp+drift*fp+self.Q@u))
            mech2=-Cpp/self.D-p.sum()*fp
            mech3=np.sum(K*(u[:,None]-u[None,:])**2)/(4*self.D)
            return np.r_[p,mech,mech2,mech3]
        I=quad_vec(integrand,-7*self.D/self.nu,7*self.D/self.nu,epsabs=1e-11,epsrel=2e-11)[0]
        Z=I[:4].sum(); I/=Z
        assert np.max(np.abs(I[:4]-self.pi))<1e-9
        assert np.ptp(I[-3:])<1e-9
        F=self.pi[:,None]*self.Q
        keep=F>0
        jump=np.sum(F[keep]*np.log(F[keep]/F.T[keep]))
        assert abs(jump-self.jump)<2e-12
        return Z,I[4],self.jump

    def law_check(self):
        # Extract an exact hold pattern from the four-state CTMC with
        # killed propagators and compare to the alternating stochastic law.
        support=[np.array([0]),np.array([1,2]),np.array([3])]
        def density(seq,times):
            row=self.pi[support[seq[0]]]
            for i,level in enumerate(seq):
                S=support[level]
                row=row@expm(self.Q[np.ix_(S,S)]*times[i])
                if i+1<len(seq):
                    row=row@self.Q[np.ix_(S,support[seq[i+1]])]
            return row.sum()
        rng=np.random.default_rng(2712)
        err=0.
        for _ in range(72):
            signs=2*rng.integers(0,2,size=6)
            seq=np.ones(11,dtype=int)
            seq[::2]=signs
            times=rng.uniform(.01,1.5,len(seq))
            p_eq=np.where(np.diff(signs)==0,self.p,1-self.p)
            pred=self.pi[0]*np.exp(-self.A*times[::2].sum()-self.B*times[1::2].sum())
            pred*=(self.A*self.B)**5*np.prod(p_eq)
            for la,ts in [(seq,times),(seq[::-1],times[::-1])]:
                err=max(err,abs(density(la,ts)-pred)/pred)
        assert err<1e-10
        return err


def table(name,cols,rows):
    with (OUT/name).open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f)
        w.writerow(cols)
        w.writerows(rows)

def histogram_bound():
    """One million independent frames at each replicate. Bins fixed in advance.
    For the dimensionless demonstration kappa=D=nu=1. A is not calibrated.
    """
    f=lambda x: 2*np.exp(-np.cosh(x))*np.array([2*np.cosh(2*x),np.cosh(x),1.])
    # Tail beyond 8 is smaller than any floating point output quoted here.
    M=np.array([quad_vec(f,lo,hi,epsabs=1e-13)[0]
                for lo,hi in zip([0,.6,1.6],[.6,1.6,8.])])
    prob=M@np.array([1.,8.,10.6])
    prob/=prob.sum()
    print("Bin probabilities",prob,"condition number",np.linalg.cond(M))
    rng=np.random.default_rng(20261227)
    rows=[]
    for n in (100000,1000000,10000000):
        counts=rng.multinomial(n,prob,size=1000)
        obs=counts/n
        rho=np.sqrt(np.log(6/.05)/(2*n))
        shifts=np.array([[-1,0,1],[1,-1,0],[0,1,-1],[1,0,-1],[-1,1,0],[0,-1,1]])
        corners=obs[:,None,:]+rho*shifts[None,:,:]
        coeff=corners@np.linalg.inv(M).T
        ok=(corners.min(axis=(1,2))>=0)&(coeff[:,:,0].min(axis=1)>0)
        vals=coeff/coeff[:,:,0:1]
        low_A=vals[:,:,1].min(axis=1)/8
        high_A=vals[:,:,1].max(axis=1)/8
        low_C=vals[:,:,2].min(axis=1)
        ok&=(low_A>0)&(low_C>=2*high_A/(high_A+1))
        d2=.5*(low_C-2*high_A/(high_A+1))/(high_A*(2*high_A+1))-1
        ok&=(d2>0)&(d2<1)
        d=np.sqrt(np.where(ok,d2,0))
        J=np.where(ok,low_A*(low_A+1)/(2*low_A+1),0)
        lower=4*J*d*np.arctanh(d)
        row=[n,*counts[0].tolist(),lower[0],np.median(lower),np.mean(lower>0),
             np.mean(lower<=RunPause().jump)]
        rows.append(row)
        print("N=%d counts=%d,%d,%d bound=%.7g median=%.7g positive=%.3f coverage=%.3f"%tuple(row))
    table("motor_bins.csv",["frames","inner_count","middle_count","outer_count",
            "first_bound","median_of_1000","positive_fraction","coverage_fraction"],rows)


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    # As functions of p the kernel entries along the antirepeat optimum
    # are low-degree polynomials in d=sqrt(1-2p). The four-basis integrals
    # make a sweep inexpensive. Directly integrate here for transparency.
    out=[]
    for p in np.linspace(.01,.5,99):
        t=RunPause(p)
        Z,m,j=t.observables()
        out.append([p,Z,m,j,m+j])
    table("motor_cost.csv",["p","normalizer","mechanical","minimal_jump","minimal_total"],out)
    x=np.linspace(-3.,3.,501)
    base=RunPause()
    Z,m,j=base.observables()
    values=np.array([base.kernel(a).sum(1)/Z for a in x])
    print("p=.2 A=kappa=nu=D=1 B=2, mechanical %.10g jump %.10g total %.10g" % (m,j,m+j))
    # Recover the rates from three unnormalized values of the stationary density,
    # after the extreme tails fix kappa, nu, and the trap center.
    y=np.array([0.,.85,1.4])
    stat=np.array([base.kernel(a).sum()/Z for a in y])
    cols=np.column_stack([2*np.cosh(2*y),np.cosh(y),np.ones_like(y)])
    scale,c1,c0=np.linalg.solve(cols,stat*np.exp(np.cosh(y)))
    AA=c1/scale/8
    BB=AA+1
    pp=1-(c0/scale-2*AA/BB)*.25/((1+AA/BB)*AA*BB)
    assert np.max(np.abs([AA-base.A,BB-base.B,pp-base.p]))<1.e-10
    print("Histogram inversion A=%.10g B=%.10g p=%.10g" % (AA,BB,pp))
    print("Run-sequence density and reversal test, worst relative error %.3g" % base.law_check())
    for pp in [.08,.23,.43]:
        full=RunPause(pp,A=.72,nu=1.2,D=1.4,kappa=1.5)
        full.observables()
        full.law_check()
    navy="#17384d";teal="#00796e";red="#bc4e38";gray="#57737d";gold="#b87718"
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"pdf.fonttype":42,
        "mathtext.fontset":"dejavusans","text.color":navy,"axes.labelcolor":navy,
        "xtick.color":gray,"ytick.color":gray,"axes.edgecolor":"#99acb3"})
    fig,(a,b)=plt.subplots(1,2,figsize=(8.8,3.35),layout="constrained")
    for i,ax in enumerate([a,b]):
        ax.spines[["top","right"]].set_visible(False)
        ax.grid(True,axis="y",color="#dbe5e5",lw=.6)
        ax.text(0,1.05,["(a)  A reversible position record","(b)  A strictly positive cost"][i],
                transform=ax.transAxes,fontsize=11,weight="bold")
    a.plot(x,values.sum(1),color=navy,lw=2.,label="All states")
    a.plot(x,values[:,0],color=teal,lw=1.6,label="Left run")
    a.plot(x,values[:,3],color=red,lw=1.6,label="Right run")
    a.plot(x,values[:,1:3].sum(1),color=gold,lw=1.6,ls="--",label="Pauses")
    a.set(xlim=(-3,3),ylabel="Stationary density",xlabel=r"Position $x$")
    a.set_ylim(0,1.08*values.sum(1).max())
    a.legend(loc="upper left",frameon=False,fontsize=8.5)
    p,Z,m,j,total=np.array(out).T
    b.fill_between(p,m,total,color="#def0ea")
    b.plot(p,total,color=navy,lw=2,label="Minimum total")
    b.plot(p,m,color=teal,lw=1.7,label="Mechanical")
    b.plot(p,j,color=red,lw=1.7,ls="--",label="Minimum jump")
    b.set(xlim=(0,.5),ylim=(0,10),ylabel="Entropy production rate",
          xlabel=r"Probability $p$ of repeating the run sign")
    b.legend(loc="upper right",frameon=False,fontsize=8.5)
    for ext in ["pdf","png"]:
        fig.savefig(OUT/f"motor.{ext}",dpi=225,bbox_inches="tight")
    plt.close(fig)


def lattice_checks():
    from invisible import lattice
    rows=[]
    for mismatch in (0.,.6):
        t=RunPause(mismatch=mismatch)
        for n in (60,120,240,480):
            h,two,four,heat=lattice(t,n)
            rows.append([t.A,t.B,h,two,four,heat])
            print("B=%.1f h=%.5g two=% .6g four=% .6g mechanical=%.8g" % (t.B,h,two,four,heat))
    table("motor_lattice.csv",["A","B","spacing","two_time","four_time","mechanical"],rows)
    assert abs(rows[3][4])<1e-5 and abs(rows[-1][4])>1.e-5


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--all",action="store_true",help="also generate plots and run the independent spatial grid")
    args=cli.parse_args()
    symbolic()
    if args.all:
        plot()
        histogram_bound()
        lattice_checks()
