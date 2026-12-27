#!/usr/bin/env python3
"""CPU reproducibility checks for the reversible position process.

Run 'python invisible.py' for exact algebra and scalar quadrature.
Run 'python invisible.py --all' for the independent spatial discretization,
the parameter tables and the two graphics. No random input is required.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import argparse
import math
import platform
from pathlib import Path
import numpy as np
import scipy
from scipy import linalg as la
from scipy import sparse as sp
from scipy.sparse.linalg import expm_multiply, spsolve
from scipy.special import kve
from scipy.integrate import quad_vec

OUT = Path(__file__).resolve().parent


def symmetric_power(n, r):
    """Matrix Sym^n([[1,r],[r,1]]) in the orthonormal count basis."""
    C = math.comb
    return np.array([
        [math.sqrt(C(n,i)/C(n,j))*sum(C(i,k)*C(n-i,j-k)*r**(i+j-2*k)
           for k in range(max(0,i+j-n),min(i,j)+1)) for j in range(n+1)]
        for i in range(n+1)], dtype=float)


class Trap:
    """Centered trap with velocities u_i = b + (2i-n) nu and positive r."""
    def __init__(self,n=1,k=1.,nu=1.,D=1.,r=.5,b=0.):
        if min(n,k,nu,D,r)<=0:
            raise ValueError("Positive n,k,nu,D,r are required.")
        self.n,self.k,self.nu,self.D,self.r,self.b = n,k,nu,D,r,b
        j = np.arange(1,n+1)
        self.u = b+(2*np.arange(n+1)-n)*nu
        self.V = np.diag(self.u)
        self.z = k*D/nu**2
        off = r*np.sqrt(j*(n+1-j))
        diag = self.u**2/(4*D)
        eig,vec = la.eigh_tridiagonal(diag,off)
        self.h = np.abs(vec[:,-1])
        self.T = np.diag(diag)+np.diag(off,1)+np.diag(off,-1)
        self.Q = (self.T-eig[-1]*np.eye(n+1))*self.h[None,:]/self.h[:,None]
        self.K0 = np.outer(self.h,self.h)*symmetric_power(n,2*r/k)
        self.orders = (self.u[:,None]+self.u[None,:])/(2*nu)
        # A common multiplier exp(z) keeps all expressions scaled near x=0.
        self.mass = 2*(D/nu)*self.K0*kve(self.orders,self.z)
        self.Z = self.mass.sum()
        self.marginal = self.mass.sum(axis=1)/self.Z
        self.sigma = (self.mass*(self.u[:,None]-self.u[None,:])**2).sum()/(4*D*self.Z)

    def force(self,x):
        return -self.k*self.D/self.nu*np.sinh(self.nu*x/self.D)

    def matrix(self,x):
        w = self.nu*x/self.D
        return self.K0*np.exp(-self.z*(np.cosh(w)-1)+self.orders*w)

    def density(self,x):
        return np.sum(self.matrix(x),axis=1)/self.Z

    def identity_residual(self,x):
        """Compare K L with L^dagger K, coefficient by coefficient."""
        D,u,Q = self.D,self.u,self.Q
        w = self.nu*x/D
        f = self.force(x)
        df = -self.k*np.cosh(w)
        F = np.diag(f+u)
        K = self.matrix(x)
        a = (f+self.orders*self.nu)/D
        K1 = K*a
        K2 = K*(a*a+df/D)
        first = K@F+F@K-2*D*K1
        zero = K@Q-Q.T@K-D*K2+F@K1+df*K
        return max(la.norm(first),la.norm(zero))/max(1.,la.norm(K))

    def direct_integrals(self):
        """Stationarity, heat, and response from generator quadrature."""
        D,u,Q,k,nu = self.D,self.u,self.Q,self.k,self.nu
        def integrand(x):
            w = nu*x/D
            f = self.force(x)
            df = -k*np.cosh(w)
            ddf = -k*nu/D*np.sinh(w)
            p = self.density(x)
            # E[u dX/dt]/D, response derivative, covariance second derivative.
            return np.array([np.sum(p),p@(u*(u+f))/D,
                             df*np.sum(p),x*(p@(D*ddf+df*(f+u)+Q@u))])
        out,_ = quad_vec(integrand,-8*D/nu,8*D/nu,
                         epsabs=2e-12,epsrel=2e-12)
        return out

    def memory(self,x):
        P = self.matrix(x)
        P /= P.sum()
        return self.u@P@self.u-(P.sum(axis=0)@self.u)**2


def accuracy(z,lam):
    return .5+1/(2*(z*kve(1,z)+lam*kve(0,z)))


def exact_checks():
    import sympy as sy
    print(f"Python {platform.python_version()}, NumPy {np.__version__}, "
          f"SciPy {scipy.__version__}, SymPy {sy.__version__}")
    q,w = sy.symbols('q w',positive=True)
    C = sy.binomial
    for n in range(1,6):
        A = sy.zeros(n+1)
        T = sy.zeros(n+1)
        for i in range(n+1):
            T[i,i] = (2*i-n)*(w-1/w)/2
            if i:
                T[i-1,i] = T[i,i-1] = q*sy.sqrt(i*(n+1-i))
            for j in range(n+1):
                A[i,j] = w**(i+j-n)*sy.sqrt(C(n,i)/C(n,j))*sum(
                    C(i,l)*C(n-i,j-l)*q**(i+j-2*l)
                    for l in range(max(0,i+j-n),min(i,j)+1))
        assert (A-A.T).applyfunc(sy.expand).is_zero_matrix
        assert (A*T-T*A).applyfunc(sy.expand).is_zero_matrix
    print("Symmetric power and commutator for n=1,...,5: exact")
    # The recurrence fixes all squared Jacobi couplings from the first.
    for n in range(1,41):
        a = [sy.Integer(0)]*(n+2)
        for i in range(n,0,-1):
            a[i] = 1+sy.Rational(i-1,i+1)*a[i+1]
            assert a[i]==sy.Rational(i*(n+1-i),n)
    print("Jacobi coefficients for n=1,...,40: exact")


def verify():
    exact_checks()
    print("Finite-state examples. q=2r/kappa, b=center of the velocity alphabet.")
    print(" n    q     b         residual       entropy       response sum   memory(x=0)")
    for n in (1,2,3,5):
        for q,b in [(.38,0.),(1.,.23),(1.9,-.15)]:
            T = Trap(n=n,k=1.,nu=.9,D=1.,r=q/2,b=b)
            err = max(T.identity_residual(x) for x in np.linspace(-3.,3.,17))
            assert err<2.e-11
            assert la.norm(T.marginal-T.h**2)<2.e-11
            assert la.norm(T.Q.sum(axis=1))<3.e-11
            mass,heat,R1,C2 = T.direct_integrals()
            correction = T.D*R1+C2
            memory = T.memory(0.)
            assert abs(mass-1)<2.e-11
            assert abs(heat-T.sigma)<2.e-10
            assert abs(correction+T.D*T.sigma)<5.e-10
            if q==1:
                assert abs(memory)<3.e-11
            else:
                assert memory*(1-q)>0
            print(f"{n:2d}  {q:4.2f} {b:6.2f} {err:15.3g} "
                  f"{T.sigma:13.8g} {correction:16.8g} {memory:13.7g}")
    print("Two-state formulas, D=kappa=nu=1.")
    print("alpha     sigma      memory(x=0)      accuracy")
    for alpha in [.35,1.,4.]:
        T = Trap(r=alpha/2)
        z = T.z
        exact = alpha*kve(0,z)/(kve(1,z)+alpha*kve(0,z))
        assert abs(T.sigma-exact)<1.e-13
        assert abs(T.memory(0.)-(1-alpha)/(1+alpha))<1.e-12
        acc = quad_vec(lambda x: T.density(x)[1],0.,8.)[0]*2
        assert abs(acc-accuracy(z,alpha*z))<1.e-11
        print(f"{alpha:4.2f}   {T.sigma:10.8f} {T.memory(0.):12.7f} {acc:17.8f}")


def lattice(T, cells, detune=0., L=4.5):
    """Independent direct chain approximation with reflecting endpoints.

    Reversible nearest-neighbor rates for each frozen velocity are
    obtained from the potential. No exact joint stationary weights
    or reversing matrix are used in constructing this discrete chain.
    """
    n = T.n
    x = np.linspace(-L,L,cells+1)
    h = x[1]-x[0]
    phi = (-T.z*np.cosh(T.nu*x/T.D)-detune*x**4/(4*T.D)
           +T.u[:,None]*x[None,:]/T.D)
    dx = np.diff(phi,axis=1)
    up,down = [T.D/h**2*np.exp(s*dx/2) for s in [1,-1]]
    blocks = []
    for i in range(n+1):
        diagonal = -np.r_[up[i],0.]-np.r_[0.,down[i]]
        blocks.append(sp.diags([down[i],diagonal,up[i]],[-1,0,1],format="csr"))
    H = sp.block_diag(blocks,format="csr")+sp.kron(T.Q,sp.eye(len(x)),format="csr")
    A = H.T.tolil()
    row = cells//2
    A[row,:] = np.ones(H.shape[0])
    rhs = np.zeros(H.shape[0])
    rhs[row] = 1.
    pi = spsolve(A.tocsc(),rhs)
    assert np.min(pi)>-1.e-9 and np.max(np.abs(pi@H))<1.e-8
    y = np.tile(x,n+1)
    def step(dt,v):
        return expm_multiply(H*dt,v)
    # Scalar stationarity makes every one-point statistic time symmetric.
    # Test a two-time fourth moment and a genuinely ordered four-time product.
    g0 = y
    g1 = np.exp(-.6*(y-.15)**2)
    g2 = np.cos(1.35*y-.4)
    g3 = y**3
    panel = step(.67,np.column_stack([g3,g0]))
    pair = pi@(g0*panel[:,0]-g3*panel[:,1])
    def word(gaps,values):
        result = values[-1]
        for t,g in zip(gaps[::-1],values[-2::-1]):
            result = g*step(t,result)
        return pi@result
    gaps=[.15,.27,.38]
    gs=[g0,g1,g2,g3]
    four = word(gaps,gs)-word(gaps[::-1],gs[::-1])
    v = np.repeat(T.u,len(x))
    power = pi@(v*(T.force(y)-detune*y**3+v))/T.D
    return np.array([h,pair,four,power])


def lattice_tests():
    rows = []
    print("Reflecting finite-difference checks, L=4.5, kappa=D=nu=1.")
    print("  n   q   cubic       dx        pair gap        four gap        heat/D")
    for n,q in [(1,2.0),(2,.7)]:
        for penalty in (0.,.25):
            T = Trap(n=n,r=q/2)
            for cells in [60,120,240,480]:
                h,two,four,heat = lattice(T,cells,detune=penalty)
                print(f"{n:3d} {q:4.1f} {penalty:6.2f} {h:10.5f} "
                      f"{two:15.6g} {four:15.6g} {heat:14.9g}")
                rows.append([n,q,penalty,h,two,four,heat])
    np.savetxt(OUT/"lattice.csv",rows,delimiter=",",fmt="%.15g",
               header="n,q,cubic,dx,pair_gap,four_frame_gap,heat_over_D",comments="")


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FuncFormatter, FixedLocator
    plt.rcParams.update({
        "font.family":"DejaVu Sans","mathtext.fontset":"dejavusans",
        "font.size":9., "axes.labelsize":9.5, "axes.titlesize":10.,
        "axes.spines.right":False,"axes.spines.top":False,"axes.linewidth":.65,
        "xtick.labelsize":8.,"ytick.labelsize":8.,"text.color":"#17384d",
        "axes.labelcolor":"#233b49","xtick.color":"#405b68","ytick.color":"#405b68",
        "xtick.major.width":.65,"ytick.major.width":.65,"legend.fontsize":8,
        "legend.frameon":False,"lines.linewidth":1.65,"pdf.fonttype":42,
        "savefig.facecolor":"white","axes.edgecolor":"#80919b",
    })
    teal,rust,blue,gray="#007975","#b2394a","#304c94","#738d97"
    fig,axes=plt.subplots(2,2,figsize=(7.4,5.55))
    fig.subplots_adjust(left=.095,right=.98,bottom=.09,top=.935,wspace=.33,hspace=.53)
    def grid(ax,title):
        ax.set_title(title,loc="left",fontweight="bold",pad=7)
        ax.grid(axis="y",color="#e2e9ed",linewidth=.6)
        ax.set_axisbelow(True)

    x=np.linspace(-2.9,2.9,401)
    T=Trap(r=1.)
    p=np.array([T.density(v) for v in x])
    current=np.array([T.matrix(v)[0,1]/T.Z for v in x])
    ax=axes[0,0]
    grid(ax,"(a)  Two overlapping populations")
    ax.plot(x,p[:,1],c=teal,label=r"$p_+$")
    ax.plot(x,p[:,0],c=rust,label=r"$p_-$")
    ax.plot(x,p.sum(axis=1),c=blue,ls="--",lw=1.3,label=r"$p_X$")
    ax.set(xlim=(-2.9,2.9),ylim=(0,.54),xlabel="Position",ylabel="Probability density")
    ax.legend(loc="upper right",borderpad=.1,handlelength=1.5)

    ax=axes[0,1]
    grid(ax,"(b)  Equal and opposite currents")
    ax.plot(x,current,c=teal)
    ax.plot(x,-current,c=rust)
    ax.axhline(0.,c=blue,ls="--",lw=1.3)
    ax.annotate("",(.55,.096),(-.55,.096),
                arrowprops=dict(arrowstyle="->",color=teal,lw=1.6))
    ax.annotate("",(-.55,-.096),(.55,-.096),
                arrowprops=dict(arrowstyle="->",color=rust,lw=1.6))
    ax.text(-2.62,.113,r"$j_+$",c=teal,fontsize=10)
    ax.text(2.,-.12,r"$j_-$",c=rust,fontsize=10)
    ax.text(-.52,.012,r"$j_X=0$",c=blue)
    ax.set(xlim=(-2.9,2.9),ylim=(-.162,.162),xlabel="Position",ylabel="Probability current")

    ax=axes[1,0]
    grid(ax,"(c)  Heat with reversible trajectories")
    q=np.geomspace(.05,20.,240)
    heat=q*kve(0,1.)/(kve(1,1.)+q*kve(0,1.))
    memory=(1-q)/(1+q)
    ax.axvline(1.,c=gray,ls=":",lw=1.)
    ax.semilogx(q,heat,c=rust,label=r"$\sigma_{\rm full}$")
    ax.semilogx(q,memory,c=teal,label=r"$\mathcal{M}(0)$")
    ax.semilogx(q,np.zeros_like(q),c=blue,ls="--",label=r"$\sigma_X$")
    ax.plot(1.,0.,"o",ms=4,c=gray)
    ax.set(xlim=(.05,20),ylim=(-1.03,1.03),xlabel=r"Switching ratio $\alpha/\kappa$",
           ylabel="Dimensionless value")
    ax.legend(loc="lower left",borderpad=.1,handlelength=1.6)
    np.savetxt(OUT/"observables.csv",np.column_stack([q,heat,memory]),
               delimiter=",",fmt="%.12g",header="alpha_over_kappa,full_rate,memory_at_zero",
               comments="")

    ax=axes[1,1]
    grid(ax,"(d)  Direct test on refined grids")
    data=np.loadtxt(OUT/"lattice.csv",delimiter=",",skiprows=1)
    for n,col,marker in [(1,teal,"o"),(2,rust,"s")]:
        for p,ls in [(0.,"-"),(.25,"--")]:
            tab=data[(data[:,0]==n)&(data[:,2]==p)]
            ax.loglog(tab[:,3],abs(tab[:,5]),marker,ls=ls,ms=4.,c=col,
                      mfc="white",mew=1.)
    ax.text(.0205,1.23e-3,"Cubic perturbation",fontsize=8.,color="#233b49")
    ax.text(.025,2.45e-6,"Matched",fontsize=8.,color="#233b49")
    ax.text(.078,2.3e-7,"2 states",fontsize=8.,color=teal)
    ax.text(.078,6.9e-7,"3 states",fontsize=8.,color=rust)
    ax.set(xlim=(.015,.175),ylim=(4.e-8,4.e-3),xlabel="Grid spacing",
           ylabel="Absolute four-time difference")
    ax.xaxis.set_major_locator(FixedLocator([.01875,.0375,.075,.15]))
    ax.xaxis.set_major_formatter(FuncFormatter(lambda v,_:f"{v:g}"))
    ax.minorticks_off()
    fig.savefig(OUT/"visibility.pdf",metadata={"CreationDate":None})
    fig.savefig(OUT/"visibility.png",dpi=240)
    plt.close(fig)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all",action="store_true")
    parser.add_argument("--figures",action="store_true")
    args=parser.parse_args()
    verify()
    if args.all:
        lattice_tests()
    if args.all or args.figures:
        if not (OUT/"lattice.csv").exists():
            parser.error("Run --all once to generate the grid data.")
        plot()
