#!/usr/bin/env python3
"""CPU checks for An activated arrow of time in a dissipative active trap.

python activation.py             exact symbolic and scalar Green-kernel tests
python activation.py --all       also simulate nonlinear filters, write tables/plots
                                 (uses weighted_edge.csv if present, or builds
                                 the file by calling edge_sampler.run(True))
python activation.py --figures   replot existing tables
python activation.py --quick     smaller Monte Carlo diagnostic, no tables overwritten

Requires NumPy, SciPy, SymPy and mpmath. --all uses Matplotlib and Numba.
No GPU, at most four CPU workers. The Monte Carlo rates are estimates of
the stationary squared predictor error. They are not estimates made by
binning or fitting a finite-memory model to the generated movies.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"
os.environ["NUMBA_NUM_THREADS"] = "4"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

from math import factorial as fac
import argparse
import math
from pathlib import Path
import platform
import numpy as np
import scipy
from scipy.integrate import solve_bvp
from scipy.sparse import diags
from scipy.sparse.linalg import splu
from scipy.special import kve

OUT = Path(__file__).resolve().parent


def coefficient(m, r):
    """Lambda_m(r), normalized per unit dimensionless time."""
    val = 0
    for k in range(m, 1, -2):
        j = (m-k)//2
        c = fac(m)//(2**j*fac(j)*fac(k))
        val += (1/(2*r)-1/(2*r+k-1))*c*c*k*k*fac(k-1)/(r+k)**2
    return (r/(1+r))**2 * val


def exact():
    import sympy as sy
    print("SymPy",sy.__version__)
    z,Y,V,r,delta = sy.symbols('z Y V r delta',positive=True)
    t = lambda q: (q-1)/(q+1)
    sh = lambda q: (q-1/q)/2
    theta = lambda q: (q+r)/(1+r*q)
    dtheta = lambda q: (1-r*r)*q/((q+r)*(1+r*q))
    # Y=exp(y), V=exp(v).  Test both nonlinear identities as rational functions.
    m0=t(Y*theta(Y))
    assert sy.cancel(sh(Y)-r*sh(Y*theta(V))-dtheta(V)*(sh(Y)-r*sh(V/Y)))==0
    assert sy.cancel(t(Y*theta(V))-m0-dtheta(Y)*(t(V*theta(Y))-m0))==0
    D=lambda f: Y*f.diff(Y)
    H0=((Y+1/Y)/2+r)/(1+r)
    assert sy.cancel(D(H0)-m0*H0)==0
    assert sy.cancel(delta*D(D(D(H0)))-sh(Y)*D(D(H0))-(r+delta)*D(H0)+sh(Y)*H0)==0
    # Verify powers using a separate solution of (r-L_OU)phi=z^m,
    # ordinary joint Gaussian moments and a Laplace integral.
    def gauss(i,j,x):
        val=0
        for t0 in range(min(i,j)+1):
            if (i-t0)%2 or (j-t0)%2: continue
            a,b=(i-t0)//2,(j-t0)//2
            val += fac(i)*fac(j)//(fac(t0)*2**(a+b)*fac(a)*fac(b))*x**t0
        return val
    def by_wick(m,q):
        # w_i is the coefficient of z^i in phi'(z)
        w={}
        v=sy.Integer(1)
        for k in range(m,0,-2):
            v=v/(q+k)
            w[k-1]=v*k
            v=v*k*(k-1)
        x=sy.Symbol('x')
        corr=sum(a*b*gauss(i,j,x) for i,a in w.items() for j,b in w.items())
        poly=sy.Poly(corr,x)
        return (q/(1+q))**2*sum(poly.nth(i)*(1/(2*q)-1/(2*q+i))
                                for i in range(1,poly.degree()+1))
    for m in (2,3,5):
        assert sy.cancel(coefficient(m,r)-by_wick(m,r))==0
    for m in range(2,11):
        for q in (sy.Rational(1,3),sy.Integer(1),sy.Rational(7,2)):
            assert sy.cancel(coefficient(m,q)-by_wick(m,q))==0
    assert sy.cancel(coefficient(3,r)/36-r/(4*(r+1)**3*(r+3)**2))==0
    assert sy.cancel(coefficient(5,r)/14400-r/(r+1)**2*(
          1/(24*(r+5)**2*(r+2))+1/(16*(r+3)**2*(r+1))))==0
    print("Filter identity, stationary solution, two Wick checks: exact")
    print("Order, Lambda_m(1), Lambda_m(1)/(m!)^2")
    for m in (2,3,5,7,9):
        h=coefficient(m,sy.Integer(1))
        print(m,h,h/fac(m)**2)


def defect(y,m):
    """Odd missing terms sinh(y) - (y+y^3/...+y^(m-2)/(m-2)!)."""
    if m<0: return -m*edge_defect(y)
    if m not in (3,5,7): raise ValueError("Choose first missed degree 3, 5 or 7")
    s=np.asarray(y)
    val=np.sinh(s)-sum(s**j/fac(j) for j in range(1,m,2))
    small=sum(s**j/fac(j) for j in range(m,22,2))
    return np.where(abs(s)<.8,small,val)


def edge_defect(y,L=.75,b=.02):
    # A C-infinity inward correction with every derivative zero at |y|=L.
    return -np.sign(y)*np.exp(-b/np.maximum(np.abs(y)-L,1.e-100))


def green(delta,g,R,n):
    """Infinitesimal shape susceptibility at r=1.

    Reversible nearest-neighbor approximation of the scalar generator.
    n intervals on each positive/negative half-axis. All sums use full grids.
    """
    y=np.linspace(-R,R,2*n+1)
    step=R/n
    c=np.cosh(y)
    k=1/(1+c)
    logw=-(c-1)/delta+np.log1p(c)
    pi=np.exp(logw-logw.max())
    pi/=pi.sum()
    adv=np.diff(logw)/2
    right=(delta/step**2)*np.exp(adv)
    left=(delta/step**2)*np.exp(-adv)
    diag=np.r_[right,0]+np.r_[0,left]
    def resolvent(j,rhs):
        # Natural elimination of this diagonally dominant M matrix keeps
        # tiny evanescent tails. Partial row pivoting can contaminate them.
        mat=diags((-left,diag+j*c,-right),(-1,0,1),format="csc")
        lu=splu(mat,permc_spec="NATURAL",diag_pivot_thresh=0.,
                options={"Equil":False})
        return lu.solve(rhs)
    v=-resolvent(1,g(y))
    vp=np.gradient(v,step,edge_order=2)
    terms=np.column_stack((k*k,k*vp,vp*vp))
    image=resolvent(2,terms)
    first=np.dot(pi*terms[:,0],image[:,2])
    last=np.dot(pi*terms[:,2],image[:,0])
    middle=np.dot(pi*terms[:,1],image[:,1])
    chi=.5*delta**2*(first+last-2*middle)
    if max(first,last)>0:
        assert abs(first-last)<2e-7*max(first,last), (first,last)
    assert chi>0 and np.isfinite(chi), (delta,chi)
    return chi


def deterministic(save=True):
    print("Green-kernel sensitivity for a smooth edge, L=.75, b=.02")
    print("     delta     coarse value      fine value   relative diff  -delta log chi")
    rows=[]
    for d in np.geomspace(.001,.12,35):
        # The edge layer needs a mesh finer than d. The largest grid has 72001 sites.
        R=3.
        n=max(2400,int(np.ceil(6*R/d)))
        coarse=green(d,edge_defect,R,n)
        fine=green(d,edge_defect,R,2*n)
        err=coarse/fine-1
        rows.append((d,coarse,fine,err,-d*np.log(fine)))
        if len(rows) in (1,4,10,18,26,35):
            print(f"{d:10.6g} {coarse:16.7g} {fine:16.7g} {err:14.5g} {-d*np.log(fine):14.7g}")
    print("Target barrier:",np.cosh(.75)-1)
    assert max(abs(x[3]) for x in rows)<0.003
    if save:
        np.savetxt(OUT/"activation_edge.csv",rows,delimiter=",",fmt="%.15g",
                   header="delta,chi_coarse,chi_fine,relative_change,minus_delta_log_chi",comments="")
    print("Green-kernel sensitivity divided by the predicted leading powers")
    print("   delta    harmonic defect   cubic-trap defect    quintic-trap defect")
    rows=[]
    for d in np.geomspace(.0001,.20,31):
        row=[d]
        for m in (3,5,7):
            chi=green(d,lambda x: defect(x,m),R=min(4.,10*np.sqrt(d)),n=5200)
            row.append(chi/(d**(m+1)*coefficient(m,1.)/fac(m)**2))
        rows.append(row)
        if len(rows) in (1,5,12,16,23,31):
            print(" ".join(f"{q:15.8g}" for q in row))
    assert max(abs(q-1) for q in rows[0][1:])<.005
    if save:
        np.savetxt(OUT/"activation_green.csv",rows,delimiter=",",fmt="%.13g",
                   header="delta,ratio_m3,ratio_m5,ratio_m7",comments="")
    return rows


def stationary(delta,r,m,zmax=10.,mesh=12000):
    """Solve the stationary system for H and E/eps^m in scaled z.
    Odd forcing. H(0)=1, E(0)=0, artificial E'(zmax)=0 in the far tail.
    Return d-theta and d'-theta' on the nonnegative half-axis.
    """
    eps=np.sqrt(delta)
    power=m if m>0 else 2
    def rhs(z,q):
        H,h,hp=q
        y=eps*z
        sh,ch=np.sinh(y),np.cosh(y)
        m0=sh/(r+ch)
        dm0=(1+r*ch)/(r+ch)**2
        b=r/(r+ch)
        g=defect(y,m)
        F=g-sh
        A=(F+delta*m0)/eps
        C=r+delta*(1-m0*m0-2*dm0)-F*m0
        return np.vstack((eps*m0*H+eps**(power+1)*h,hp,
                           C*h-A*hp+b*(g/eps**power)*H))
    def bc(a,b): return np.array([a[0]-1,a[1],b[2]])
    z=np.linspace(0.,zmax,201)
    init=np.zeros((3,len(z)))
    init[0]=np.cosh(eps*z/2)**2
    sol=solve_bvp(rhs,bc,z,init,tol=1e-8,max_nodes=45000)
    if not sol.success: raise RuntimeError(sol.message)
    z=np.linspace(0.,zmax,mesh+1)
    H,h,hp=sol.sol(z)
    y=eps*z
    ch=np.cosh(y)
    m0=np.sinh(y)/(r+ch)
    dm0=(1+r*ch)/(r+ch)**2
    dm=eps**power*h/H
    post=m0+dm
    dmp=eps**(power-1)*hp/H-dm*post
    if max(abs(post))>=1. or min(H)<=0: raise ArithmeticError("Invalid stationary profile")
    ds=2*np.arctanh(dm/(1.-m0*post))
    dsprime=2*(dmp+dm0*(post+m0)*dm/(1.-m0*m0))/(1.-post*post)
    return z,ds,dsprime


def check_stationary():
    print("Effect of moving the BVP outer boundary from 10 to 12 thermal lengths.")
    for d,r,m in [(.02,1.,3),(.02,1.,5),(.16,1.,5),(.04,.4,3),(.04,2.,5),(.12,1.,-1.)]:
        z,a,b=stationary(d,r,m,zmax=10.,mesh=10000)
        _,u,v=stationary(d,r,m,zmax=12.,mesh=12000)
        n=np.searchsorted(z,6.)
        e1=np.max(np.abs(a[:n]-u[:n]))/np.max(np.abs(a[:n]))
        e2=np.max(np.abs(b[:n]-v[:n]))/np.max(np.abs(b[:n]))
        print(f"delta={d}, r={r}, m={m}  max relative profile changes at |z|<6: {e1:.3g} {e2:.3g}")
        assert max(e1,e2)<1e-5


def rare_check():
    """A high-precision independent solve of the rarest edge-shape example.
    Odd symmetry allows a half-axis solve. The origin has Dirichlet condition
    for the odd solution and reflection for the subsequent even resolvents.
    """
    import mpmath as mp
    mp.mp.dps=70
    d=mp.mpf("0.001")
    R=mp.mpf("1.25")
    n=2500
    h=R/n
    y=[i*h for i in range(n+1)]
    c=[mp.cosh(x) for x in y]
    k=[1/(1+a) for a in c]
    weight=[(1+a)*mp.exp(-(a-1)/d) for a in c]
    right=[d/h**2*mp.sqrt(weight[i+1]/weight[i]) for i in range(n)]+[mp.mpf(0)]
    left=[mp.mpf(0)]+[d/h**2*mp.sqrt(weight[i-1]/weight[i]) for i in range(1,n+1)]
    def thomas(order,rhs,odd=False):
        # Explicit elimination in arbitrary-precision arithmetic.
        u=right.copy()
        u[0]*=2
        a=[u[i]+left[i]+order*c[i] for i in range(n+1)]
        b=rhs.copy()
        if odd:
            a[0]=mp.mpf(1)
            u[0]=b[0]=mp.mpf(0)
        for i in range(1,n+1):
            f=left[i]/a[i-1]
            a[i]-=f*u[i-1]
            b[i]+=f*b[i-1]
        b[-1]/=a[-1]
        for i in range(n-1,-1,-1): b[i]=(b[i]+u[i]*b[i+1])/a[i]
        return b
    L=mp.mpf(".75")
    v=thomas(1,[mp.exp(-mp.mpf(".02")/(x-L)) if x>L else mp.mpf(0) for x in y],True)
    vp=[v[1]/h]+[(v[i+1]-v[i-1])/(2*h) for i in range(1,n)]
    vp.append((3*v[-1]-4*v[-2]+v[-3])/(2*h))
    a=thomas(2,[x**2 for x in k])
    b=thomas(2,[x*t for x,t in zip(k,vp)])
    weight[0]/=2
    chi=d*d*sum(w*t*(t*x-j*y0) for w,t,x,j,y0 in zip(weight,vp,a,k,b))/sum(weight)
    dbl=green(float(d),edge_defect,float(R),n)
    print("70-digit half-axis Thomas vs sparse full-grid solve (d=.001, R=1.25, h=.0005)")
    print(" high precision",mp.nstr(chi,18),"double",f"{dbl:.16g}","rel. change",float(dbl/chi-1))
    assert abs(float(dbl/chi-1))<1e-9
    for R,n in [(2.,24000),(3.,36000),(4.,48000)]:
        print(" domain check at h=1/12000, R=",R,"chi=",green(.001,edge_defect,R,n))
    mp.mp.dps=15


def make_mc():
    from numba import njit,prange
    @njit
    def force(y,m):
        if m<0:
            if abs(y)<=.75: return -math.sinh(y)
            return -math.sinh(y)+m*math.copysign(math.exp(-.02/(abs(y)-.75)),y)
        if m==3: return -y
        if m==5: return -y*(1.+y*y/6.)
        return -y*(1.+y*y*(1./6.+y*y/120.))

    @njit(parallel=True)
    def sample(delta,r,m,dt,stride,burn,nstep,nb,seed,dz,ds,dsprime):
        """Independent records, exact telegraph skeleton and Heun drift update.
        Directly evolves both filters without using their matched relation.
        """
        out=np.zeros((nb,4))
        sig=math.sqrt(2.*delta*dt)
        prob=-.5*math.expm1(-r*dt)
        scale=(1.-r)/(1.+r)
        width=math.sqrt(delta)*dz
        for chain in prange(nb):
            np.random.seed(seed+chain)
            y=0.
            u=0.
            v=0.
            s=1. if np.random.random()<.5 else -1.
            ss=0.
            ff=0.
            count=0
            zmax=0.
            for it in range(burn+nstep):
                sn=-s if np.random.random()<prob else s
                noise=sig*np.random.randn()
                f=force(y,m)
                yp=y+dt*(f+delta*s)+noise
                yn=y+.5*dt*(f+force(yp,m)+delta*(s+sn))+noise
                a=-f-r*math.sinh(y+u)
                b=-f-r*math.sinh(v-y)
                fn=force(yn,m)
                u+=.5*dt*(a-fn-r*math.sinh(yn+u+dt*a))
                v+=.5*dt*(b-fn-r*math.sinh(v+dt*b-yn))
                y=yn
                s=sn
                if it<burn or (it-burn)%stride: continue
                z=abs(y)/width
                if z>zmax: zmax=z
                i=int(z)
                if i>=len(ds)-1 or not math.isfinite(z):
                    ss=math.nan
                    break
                w=z-i
                e=(1.-w)*ds[i]+w*ds[i+1]
                if y<0: e=-e
                ep=(1.-w)*dsprime[i]+w*dsprime[i+1]
                d=2.*math.atanh(scale*math.tanh(.5*y))+e
                dp=(1.-r*r)/(1.+r*r+2.*r*math.cosh(y))+ep
                mean=math.tanh(.5*(y+d))
                retro=math.tanh(.5*(v+d))
                D=math.tanh(.5*(y+u))-mean-dp*(retro-mean)
                ss+=D*D
                ff+=delta+s*fn
                count+=1
            out[chain,0]=ss*.25*delta/max(count,1)
            out[chain,1]=ff/max(count,1)
            out[chain,2]=count
            out[chain,3]=zmax*dz
        return out
    return sample


def monte_carlo(quick=False):
    import numba
    print("Numba",numba.__version__,"CPU workers",numba.get_num_threads(),
          "seed = 702009 + 2000*case_index + record_index, both start at 0")
    sampler=make_mc()
    # At full resolution each independent trajectory spans 600 dimensionless
    # time units following 40 units of burn-in. A separate seed is used for
    # every trajectory. Standard errors are over independent trajectories.
    nb,duration=(24,80.) if quick else (240,600.)
    print("records",nb,"duration",duration,"burn",40,"reporting step",.04)
    settings=[(d,1.,m,.01) for m in (3,5) for d in (.004,.01,.025,.06,.14)]
    settings+=[(.025,.4,3,.005),(.025,2.,5,.005)]
    settings+=[(.01,1.,m,.0025) for m in (3,5)]
    if quick: settings=[settings[i] for i in (0,6,9,10,11)]
    print(" delta    r   m      dt          rate      std.err.  ratio to leading   full        max |z|")
    rows=[]
    for i,(d,r,m,dt) in enumerate(settings):
        z,ds,dp=stationary(d,r,m)
        stride=round(.04/dt)
        nstep=round(duration/dt)
        tab=sampler(d,r,m,dt,stride,round(40./dt),nstep,nb,702009+2000*i,z[1],ds,dp)
        assert np.isfinite(tab).all() and (tab[:,2]==nstep//stride).all()
        val,full=tab[:,:2].mean(axis=0)
        err,fe=tab[:,:2].std(axis=0,ddof=1)/np.sqrt(nb)
        target=coefficient(m,r)/fac(m)**2*d**(m+1)
        ratio=val/target
        print(f"{d:6.3g} {r:4.1f} {m:3d} {dt:7.4g} {val:13.6g} {err:12.4g}  {ratio:12.6g} {full:11.6g} {tab[:,3].max():9.3f}",flush=True)
        rows.append((d,r,m,dt,val,err,target,ratio,full,fe,tab[:,3].max()))
    if not quick:
        np.savetxt(OUT/"activation_paths.csv",rows,fmt="%.12g",delimiter=",",
                 header="delta,r,first_defect_degree,dt,visible_rate,se,leading,ratio,full_rate,se_full,max_thermal_displacement",
                 comments="")

def edge_mc(quick=False):
    """Direct nonlinear filters for a fixed edge defect. A negative selector
    in make_mc specifies minus the defect amplitude, outside |y|=.75.
    """
    sampler=make_mc()
    nb,duration=(16,40.) if quick else (160,420.)
    print("Direct nonlinear-path check of the smooth edge.")
    print("seed=302009+2000*case_index+record_index; r=1, L=.75, b=.02")
    print("records",nb,"duration",duration,"burn",30,"reporting interval",.02)
    print("delta amplitude   dt       visible rate      se        chi*A^2       ratio")
    rows=[]
    cases=[(.12,.1,.0025),(.12,1.,.0025),(.12,1.,.000625),
           (.08,.1,.0025),(.08,1.,.0025),(.08,1.,.000625),(.06,1.,.0025)]
    if quick: cases=[cases[0],cases[2]]
    for i,(d,A,dt) in enumerate(cases):
        z,ds,dp=stationary(d,1.,-A)
        stride=round(.02/dt)
        nstep=round(duration/dt)
        tab=sampler(d,1.,-A,dt,stride,round(30./dt),nstep,nb,302009+2000*i,z[1],ds,dp)
        assert np.isfinite(tab).all() and (tab[:,2]==nstep//stride).all()
        val,full=tab[:,:2].mean(axis=0)
        err,fe=tab[:,:2].std(axis=0,ddof=1)/np.sqrt(nb)
        target=A*A*green(d,edge_defect,3.,6000)
        print(f"{d:5.3g} {A:8.2g} {dt:9.6g} {val:14.7g} {err:11.4g} {target:13.6g} {val/target:8.6g}",flush=True)
        rows.append((d,A,dt,val,err,target,val/target,full,fe))
    if not quick:
        np.savetxt(OUT/"activation_edge_paths.csv",rows,fmt="%.12g",delimiter=",",
                 header="delta,amplitude,dt,visible_rate,se,amplitude_squared_chi,ratio,full_rate,se_full",
                 comments="")


def edge_prefactor(d,L=.75,b=.02,amplitude=1.):
    if L==0: return amplitude**2*d**(4./3.)/(np.sqrt(3.)*(2*b)**(2./3.))
    f=np.sinh(L)
    c=np.cosh(L)
    x=np.sqrt(2*b/f)
    return amplitude**2*2/(f**2*(1+c))*np.sqrt(x/(2*f))*d**2.25*np.exp(-c*b/f)


def scaled_green(d,L=.75,b=.02,span=32.,points=28):
    """Conjugate the scalar resolvents by sqrt(P0) before extracting the
    exponential factor. Works much farther into the tail than unscaled
    probabilities. Only the positive edge is needed by reflection.
    The continuum bound k^2/(2+d) <= G2 k^2 <= k^2/(2-2d) brackets the
    missing smooth factor. This bracket alone does not bound numerical error.
    """
    from scipy.linalg import solve_banded
    from scipy.integrate import quad
    f=np.sinh(L)
    c=np.cosh(L)
    if L>0:
        x=np.sqrt(2*b/f)
        center=np.sqrt(d)*x
        width=d**.75*np.sqrt(x/(2*f))
    else:
        center=(2*b*d)**(1./3.)
        width=np.sqrt(d/3.)
    n=int(round(span*points))
    h=width/points
    t=center+np.arange(-n,n+1)*h
    y=L+t
    assert y.min()>0 and d<1
    s=np.sinh(y)
    ch=np.cosh(y)
    k=1/(1+ch)
    logder=(-s/d+np.tanh(.5*y))/2
    prime=(-ch/d+k)/2
    def resolvent(j,rhs):
        diag=2*d/h**2+j*ch+d*(logder**2+prime)
        off=-d/h**2*np.ones_like(diag)
        return solve_banded((1,1),np.vstack((off,diag,off)),rhs)
    partition=2*np.sqrt(d)*quad(lambda z:(1+np.cosh(np.sqrt(d)*z))*
                 np.exp(-2*np.sinh(np.sqrt(d)*z/2)**2/d),0,12.,epsabs=1e-13)[0]
    positive=t>0
    T=t[positive]
    # Stable evaluation of the removed-exponent source for a unit inward force.
    if L>0:
        exponent=-(2*c*np.sinh(T/2)**2+f*defect(T,3))/(2*d)
        exponent-=(np.sqrt(f*T/(2*d))-np.sqrt(b/T))**2
    else:
        exponent=-sum(T**j/fac(j) for j in range(4,20,2))/(2*d)
        exponent-=center**2/(4*d)*(T/center-1.)**2*(1.+2.*center/T)
    source=np.zeros_like(y)
    source[positive]=np.sqrt((1+ch[positive])/partition)*np.exp(exponent)
    v=resolvent(1,source)
    dv=np.gradient(v,h,edge_order=2)-logder*v
    w=k*dv
    direct=h*np.dot(w,w)
    cross=h*np.dot(w,resolvent(2,w))
    pref=edge_prefactor(d,L,b)
    low=2*d*d*(direct/(2+d)-cross)/pref
    high=2*d*d*(direct/(2-2*d)-cross)/pref
    return low,high


def scaled_checks(save=True):
    print("Rescaled reversible Green calculation for the sharp edge prefactor")
    print("delta, lower estimate, upper estimate, relative change on refinement")
    rows=[]
    for d in np.geomspace(1e-3,1.e-11,33):
        lo0,hi0=scaled_green(d,span=26.,points=25)
        lo,hi=scaled_green(d,span=36.,points=55)
        err=(lo0+hi0)/(lo+hi)-1
        rows.append((d,lo,hi,err))
        if len(rows)%4==1: print(f"{d:11.3g} {lo:15.10f} {hi:15.10f} {err:12.3g}")
        assert 0.<lo<=hi and abs(err)<5.e-4
    # Compare at the overlap where direct unscaled values are representable.
    d=.001
    ratio=green(d,edge_defect,2.,48000)*np.exp((np.cosh(.75)-1)/d
              +2*np.sqrt(.04*np.sinh(.75)/d))/edge_prefactor(d)
    print("Unscaled-grid ratio at d=.001, R=2, h=1/24000:",ratio)
    assert rows[0][1]-.001<ratio<rows[0][2]+.001
    assert abs(rows[-1][2]-1)<.002
    if save:
        np.savetxt(OUT/"activation_scaled.csv",rows,fmt="%.14g",delimiter=",",
                   header="delta,ratio_lower_estimate,ratio_upper_estimate,relative_grid_change",
                   comments="")


    print("Scaled calculation for the zero-radius flat defect")
    print("delta, ratio to center asymptotic, relative grid change")
    rows=[]
    for d in np.geomspace(1e-11,1.e-23,25):
        lo0,hi0=scaled_green(d,L=0.,span=24.,points=26)
        lo,hi=scaled_green(d,L=0.,span=33.,points=55)
        err=(lo0+hi0)/(lo+hi)-1
        rows.append((d,.5*(lo+hi),err))
        if len(rows)%4==1: print(f"{d:11.3g} {lo:15.10f} {err:12.3g}")
        assert .85<lo<1.15 and abs(err)<5.e-4
    assert abs(rows[-1][1]-1)<1.e-4
    if save:
        np.savetxt(OUT/"activation_center.csv",rows,fmt="%.14g",delimiter=",",
                   header="delta,ratio,relative_grid_change",comments="")


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from scipy.special import expn
    from matplotlib.ticker import LogLocator,FixedLocator
    def read(name): return np.loadtxt(OUT/(name+".csv"),delimiter=",",skiprows=1)
    mc=read("activation_paths")
    edge=read("activation_edge")
    scaled=read("activation_scaled")
    weight=read("weighted_edge")
    direct=read("activation_edge_paths")
    center=read("activation_center")
    print("Matplotlib",matplotlib.__version__)
    ink="#172f43"; teal="#007a73"; rust="#b64c2d"; blue="#3a5f98"; gold="#ad761f"
    gray="#6c7f8b"
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9.15,
        "mathtext.fontset":"dejavusans","axes.linewidth":.7,"axes.edgecolor":"#70828c",
        "axes.labelcolor":ink,"text.color":ink,"xtick.color":"#445965","ytick.color":"#445965",
        "xtick.labelsize":8.1,"ytick.labelsize":8.1,"legend.fontsize":8.05,
        "axes.spines.top":False,"axes.spines.right":False,"lines.linewidth":1.65,
        "legend.frameon":False,"pdf.fonttype":42})
    def setup(ax,title):
        ax.set_title(title,loc="left",color=ink,weight="bold",size=10.25,pad=8)
        ax.grid(axis="y",color="#dae4e7",lw=.55,zorder=-2)
        ax.set_axisbelow(True)
    L=.75; b=.02
    s=np.sinh(L); c=np.cosh(L)
    fig,axes=plt.subplots(2,2,figsize=(8.25,5.85))
    fig.subplots_adjust(left=.099,right=.987,top=.941,bottom=.092,wspace=.26,hspace=.43)
    ax=axes[0,0]
    setup(ax,"(a)  A barrier on a single slope")
    y=np.linspace(-1.35,1.35,650)
    t=np.maximum(abs(y)-L,1.e-60)
    p0=np.cosh(y)-1.
    p=p0+t*expn(2,b/t)
    ax.axvspan(-L,L,color="#e8f5f0",zorder=-5)
    ax.plot(y,p0,ls="--",lw=1.45,color=blue,zorder=3)
    ax.plot(y,p,color=rust,zorder=4)
    mask=abs(y)<=L
    ax.plot(y[mask],p0[mask],color=teal,lw=1.95,zorder=5)
    ax.axhline(c-1,ls=":",lw=1.2,color=gray)
    ax.plot([-L,L],[c-1]*2,"o",color=ink,ms=4.5,mec="white",mew=.65,zorder=6)
    ax.annotate("",xy=(0,c-1),xytext=(0,.002),
             arrowprops={"arrowstyle":"<->","color":ink,"lw":1.})
    ax.text(.052,.105,r"$\Delta\Phi$",size=8.)
    ax.text(0,1.27,"Matched core",color=teal,ha="center",weight="bold",size=8.5)
    ax.text(0,1.02,r"$\Phi=\cosh y-1$",ha="center",color=teal,size=8.25)
    ax.text(0,.66,r"$L=0.75$",ha="center",color=ink,size=8.5)
    ax.set(xlim=(-1.35,1.35),ylim=(-.054,1.72),xticks=[-1.25,-.75,0,.75,1.25],
            xlabel=r"Position $y$",ylabel=r"Potential $\Phi(y)$")
    ax=axes[0,1]
    setup(ax,"(b)  First mismatch and the power law")
    q=np.geomspace(.003,.18,160)
    ax.loglog(q,.5*q,color=gray,ls="--",lw=1.6)
    for m,col,mark in [(3,teal,"o"),(5,rust,"s")]:
        ax.loglog(q,coefficient(m,1.)/fac(m)**2*q**(m+1),color=col)
        tab=mc[(mc[:,1]==1)&(mc[:,2]==m)&(mc[:,3]==.01)]
        ax.errorbar(tab[:,0],tab[:,4],yerr=2*tab[:,5],fmt=mark,ms=4.9,color=col,
                mfc="white",mew=1.15,elinewidth=1.,lw=0,zorder=4)
    ax.set(xlim=(.0028,.2),ylim=(1.5e-19,1.),xlabel=r"Noise strength $\delta$",
            ylabel=r"Rate in trap units")
    ax.set_yticks([1e-18,1e-14,1e-10,1e-6,1e-2])
    ax.text(.0045,.025,r"Full  $\delta/2$",color=gray,fontsize=8.3)
    ax.text(.0044,1.8e-10,r"Harmonic  $\propto\delta^4$",color=teal,fontsize=8.4)
    ax.text(.023,4.e-17,r"Quartic  $\propto\delta^6$",color=rust,fontsize=8.4)
    ax=axes[1,0]
    setup(ax,"(c)  The activation energy")
    base=weight[weight[:,1]==0]
    ref=weight[weight[:,1]==1]
    q=np.geomspace(2.e-7,.067,260)
    ax.plot(np.sqrt(q),(c-1)+2*np.sqrt(2*b*s*q)-q*np.log(edge_prefactor(q)),color=blue,
            ls="--",lw=1.5,label="Sharp asymptotic")
    a=base[base[:,0]<=.06]
    ax.errorbar(np.sqrt(a[:,0]),a[:,16],yerr=2*a[:,0]*a[:,12],fmt="o",ms=4.3,
                color=teal,elinewidth=.85,mew=.9,mfc="white",zorder=4,label="Weighted paths")
    ax.axhline(c-1,ls=":",lw=1.3,color=ink)
    ax.text(.11,.317,r"$\cosh L-1=0.29468\ldots$",color=ink,size=8.)
    ax.set(xlim=(-.004,.26),ylim=(.24,1.07),xlabel=r"Thermal width $\sqrt{\delta}$",
            ylabel=r"$-\delta\log(\mathcal{I}/\kappa)$")
    ax.legend(loc="upper left",handlelength=1.8,labelspacing=.35)
    ax=axes[1,1]
    setup(ax,"(d)  Resolving the prefactor")
    z=edge[:,0]
    edge_ratio=edge[:,2]*np.exp((c-1)/z+2*np.sqrt(2*b*s/z))/edge_prefactor(z)
    grid_x=np.r_[scaled[1:,0][::-1],z]
    grid_y=np.r_[scaled[1:,1:3].mean(axis=1)[::-1],edge_ratio]
    ax.axhline(1.,ls=":",lw=1.05,color=ink)
    ax.semilogx(grid_x,grid_y,ls="--",color=rust,label="Shape response")
    ax.errorbar(base[:,0],base[:,14],yerr=2*base[:,15],fmt="o",ms=4.5,
                color=teal,elinewidth=.85,mew=1,mfc="white",capsize=1.75,label="Fixed amplitude",zorder=4)
    ax.set(xlim=(6e-6,.18),ylim=(-.02,1.07),xlabel=r"Noise strength $\delta$",
            ylabel="Rate / sharp asymptotic")
    ax.xaxis.set_major_locator(LogLocator(10,numticks=6))
    ax.legend(loc="lower left",handlelength=1.8,labelspacing=.32)
    fig.savefig(OUT/"edge_law.pdf",metadata={"CreationDate":None})
    fig.savefig(OUT/"edge_law.png",dpi=250)
    plt.close(fig)

    fig,(ax,az)=plt.subplots(1,2,figsize=(8.25,3.02))
    fig.subplots_adjust(left=.092,right=.984,top=.875,bottom=.178,wspace=.31)
    setup(ax,"(a)  Two trajectory calculations")
    def green_ratio(d):
        if d<.001: return float(np.mean(scaled_green(d,span=36.,points=55)))
        v=green(d,edge_defect,3.,max(9600,int(np.ceil(36/d))))
        return v*np.exp((c-1)/d+2*np.sqrt(2*b*s/d))/edge_prefactor(d)
    for tab,col,mark,txt in [(base,teal,"o","Weighted"),(ref,blue,"s","Refined")]:
        f=np.array([green_ratio(d) for d in tab[:,0]])
        ax.errorbar(tab[:,0],tab[:,14]/f,yerr=2*tab[:,15]/f,fmt=mark,color=col,
                    ms=4.8,mfc="white",mew=.95,elinewidth=.8,label=txt)
    tab=direct[direct[:,1]==1.]
    ax.errorbar(tab[:,0],tab[:,6],yerr=2*tab[:,4]/tab[:,5],fmt="x",color=rust,ms=5.,
                mew=1.35,elinewidth=1.,label="Direct",zorder=5)
    ax.set_xscale("log")
    ax.set(xlim=(6e-6,.19),ylim=(.18,1.12),xlabel=r"Noise strength $\delta$",
             ylabel=r"Path rate / $\chi_\delta$")
    ax.axhline(1.,color=ink,ls=":",lw=.95)
    ax.legend(loc="lower left",handlelength=1.3,labelspacing=.32)
    setup(az,"(b)  Exponentially scaled Green kernels")
    z=scaled[:,0]
    err=1.-scaled[:,1:3].mean(axis=1)
    az.loglog(z,err,"o-",ms=3.4,lw=1.1,mfc="white",color=teal)
    az.loglog(center[:,0],1.-center[:,1],"s-",ms=3.2,lw=1.05,mfc="white",color=rust)
    az.text(2.e-23,.004,r"Flat center  $L=0$",fontsize=8.35,color=rust)
    az.text(1.e-9,.000045,r"Edge  $L=0.75$",fontsize=8.35,color=teal)
    az.set(xlim=(2.e-24,.01),ylim=(1.e-6,.6),xlabel=r"Noise strength $\delta$",
            ylabel=r"$1-\chi_\delta\,/\,\mathrm{asymptotic}$")
    az.xaxis.set_major_locator(FixedLocator([1.e-23,1.e-18,1.e-13,1.e-8,1.e-3]))
    az.minorticks_off()
    fig.savefig(OUT/"edge_checks.pdf",metadata={"CreationDate":None})
    fig.savefig(OUT/"edge_checks.png",dpi=250)
    plt.close(fig)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--all",action="store_true")
    group.add_argument("--quick",action="store_true")
    group.add_argument("--figures",action="store_true")
    args=parser.parse_args()
    print("Python",platform.python_version(),"NumPy",np.__version__,"SciPy",scipy.__version__)
    if args.figures:
        plot()
        return
    exact()
    deterministic(save=args.all)
    rare_check()
    scaled_checks(save=args.all)
    check_stationary()
    if args.quick or args.all:
        monte_carlo(args.quick)
        edge_mc(args.quick)
    if args.all:
        if not (OUT/"weighted_edge.csv").exists():
            import edge_sampler
            edge_sampler.run(True)
        plot()


if __name__=="__main__":
    main()
