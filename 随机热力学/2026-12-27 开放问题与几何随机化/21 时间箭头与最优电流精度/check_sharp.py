"""Reproducibility checks for the supplemental sharp lower bounds.

Uses Python 3.10+, NumPy, SciPy and SymPy. Run with no arguments.
No downloads, random seeds, fitting data or external inputs are required.
The jump-process test forms the full six by six matrices. The torus
test discretizes the symmetric transverse dynamics before evaluating
the complete spectral response. Finite calculations check the formulas.
"""
from pathlib import Path
import json
import math
import sys
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import brentq
import sympy as sy

OUT = Path(__file__).resolve().with_name("sharp_checks.json")
MSTAR = (1 + math.sqrt(3))/3
VSTAR = 1/(2*(10 + 6*math.sqrt(3)))
GAMMA = 2*math.sqrt(3) - 3


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def symbolic():
    done = []

    def check(expr, title):
        if sy.simplify(sy.factor(expr)) != 0:
            raise ArithmeticError(title)
        done.append(title)

    t,p,q,v,x = sy.symbols("t p q v x", positive=True)
    phi = 1 - sy.sqrt((1-t)/(1+3*t))
    ft = t*phi
    check(sy.diff(ft,t,3) - 12*(2*t-1)*sy.diff(phi,t)
          / ((1-t)*(1+3*t))**2, "third derivative of t phi")
    check(sy.diff(phi,t,2)*(1-t)*(1+3*t) - (6*t-4)*sy.diff(phi,t),
          "curvature of phi")
    tt = lambda z:(1-z*z)/(1+3*z*z)
    fp = lambda z:1 + 1/(8*z) - 3*z/4 - 3*z**3/8
    check(sy.diff(tt(p)*(1-p),p)/sy.diff(tt(p),p) - fp(p),
          "parametric derivative")
    sec = (tt(q)*(1-q)-tt(p)*(1-p))/(tt(q)-tt(p))
    check(2*sec-fp(p)-fp(q)-(p-q)**2*(p*q*(3*(p*p+3*p*q+q*q)+2)-1)
          /(8*p*q*(p+q)), "common tangent factor")
    qs = 2/sy.sqrt(3)-1
    check(tt(qs)-(1+sy.sqrt(3))/3, "limiting contact")
    check(qs*(3*(1+3*qs+qs**2)+2)-1,"endpoint equation")
    check(2*tt(qs)/(1-tt(qs))-(10+6*sy.sqrt(3)), "cutoff crossover")
    check((1-qs)/tt(qs)-2*(2*sy.sqrt(3)-3), "support slope")
    check(sy.diff((1-p)/tt(p),p).subs(p,qs),"minimum ratio")
    check(qs**2/(1-qs**2)-1/(2*(10+6*sy.sqrt(3))), "zero-cutoff eigenvalue")
    m,k = sy.symbols("m k",positive=True)
    t2=(m-t)/(1-k*t)
    prob=(t2-m)/(t2-t)
    check(prob*t+(1-prob)*t2-m,"mean constraint")
    check(prob/t+(1-prob)/t2-k,"reciprocal mean constraint")
    al,be,lam,psi,U=sy.symbols("al be lam psi U",positive=True)
    mu=U*(al+be-psi)/(lam*al*be)
    dpsi=U*(psi-al)*(psi-be)/(al*be)
    check(dpsi+lam*mu*psi-U, "two-mode elliptic equation")
    check(U*psi-(al+be)*U+lam*al*be*mu,"two-mode mass equation")
    s,z2=sy.symbols("s z2",positive=True)
    rho=sy.sqrt(2*z2-1)
    mix=(1+s/rho)/2
    check((2*mix-1)*rho-s,"Poisson mixture first moment")
    check((1+rho**2)/2-z2,"Poisson mixture second moment")
    R=sy.symbols("R",positive=True)
    check((2*p**2/(1-p**2)).subs(p,sy.sqrt(R/(R+2)))-R,
          "Poisson variance")
    eps,y=sy.symbols("eps y",positive=True)
    kernel=(1-sy.sqrt(1-eps**2)*sy.cos(y*sy.atanh(eps)))/eps**2
    check(sy.limit(kernel,eps,0)-(1+y**2)/2,"weak bias tilted kernel")
    L=sy.Matrix([[1,-1],[-1,1]])
    vec=sy.Matrix([p,1-p])
    J,d=sy.symbols("J d",positive=True)
    G=sy.diag(d*q,d*(1-q))+J*L/2
    check((vec.T*G.inv()*vec)[0]-1/d-(p-q)**2/(d*q*(1-q)+J/2),
          "two-triangle precision")
    check((vec*vec.T+p*(1-p)*L-sy.diag(p,1-p)).norm(),
          "centered rank-one correction")
    rho2=(1-eps)/(1+eps)
    check(eps*(1+rho2)/(1-rho2)-1,"folded Cauchy integral")
    cz,n,E=sy.symbols("cz n E",positive=True)
    check(cz*n**2/2+E*(1+y**2)+n*y*sy.sqrt(2*E*cz)
          -E*(1+(y+n*sy.sqrt(cz/(2*E)))**2),"longitudinal square")
    g=sy.symbols("g",positive=True)
    check((g-1/d)*(d*q*(1-q)+d*q*(1-q)/(4*v))
          -(g*d-1)*q*(1-q)*(1+1/(4*v)),"uniform triangle shift")
    c=sy.symbols("c",positive=True)
    z=sy.sqrt(1+2*c+(c*eps)**2)
    w=(1-eps)/(1+c*eps**2+eps*z)
    check(eps*(1+w)/(z*(1-w))-(1-1/z)/c,"general folded Cauchy integral")
    slope=(2+c)*(1-1/z)/(2*c)
    check(slope.subs(eps,1).subs(sy.sqrt(1+2*c+c**2),1+c)
          -(2+c)/(2*(1+c)),"unit-bias slope")
    cstar=10+6*sy.sqrt(3)
    check(sy.sqrtdenest(slope.subs({eps:0,c:cstar}))-(2*sy.sqrt(3)-3),
          "zero-bias slope")
    check(sy.diff(slope,eps,2).subs(eps,0)/2-c*(c+2)/(4*(1+2*c)**sy.Rational(3,2)),
          "quadratic bias correction")
    check((vec.T*(d*sy.diag(q,1-q)*v+J*L).inv()*vec)[0]-1/(d*v)
          -(p-q)**2/(d*q*(1-q)*v+J),"tilted two-triangle completion")
    return done


def phi(t):
    # Rationalize the numerator to retain accuracy as t approaches zero.
    return 4*t/(1+3*t+np.sqrt((1-t)*(1+3*t)))


def contacts(m,k):
    require(0<m<MSTAR and m*k>1,"interior data required")
    def t2(u):
        return (m-u)/(1-k*u)
    def residual(u,v):
        p,q = [math.sqrt(max(0,(1-t)/(1+3*t))) for t in (u,v)]
        return p*q*(3*(p*p+3*p*q+q*q)+2)-1
    if m<=.5:
        # Solving for the larger contact avoids cancellation as k grows.
        t1=lambda z:(z-m)/(k*z-1)
        hi=brentq(lambda z:residual(t1(z),z),.5,MSTAR,xtol=5e-15)
        return t1(hi),hi
    lo=brentq(lambda z:residual(z,t2(z)),0,min(.5,(1-m)/(k-1)),xtol=5e-15)
    return lo,t2(lo)


def law(m,k,t1=None):
    if t1 is None:
        t1,t2=contacts(m,k)
    else:
        t2=(m-t1)/(1-k*t1)
    prob=np.array([(t2-m)/(t2-t1),(m-t1)/(t2-t1)])
    t=np.array([t1,t2])
    v=(1/t-1)/4
    require(0<t1<m<t2<1 and min(prob)>0,"support")
    require(abs(prob@t/m-1)+abs(prob@(1/t)/k-1)<1e-10,"moments")
    return prob,v,float(prob@phi(t))


def support_tests():
    # Evaluate the tangent polynomial independently from the factorization.
    grid=np.linspace(0,1,6001)
    grid_F=grid*phi(grid)
    worst=0.
    tests=[]
    for m in (.08,.25,.48,.50,.53,.72,.90):
        for ratio in (1.02,1.4,4.,20.):
            k=ratio/m
            u,v=contacts(m,k)
            a,b=[phi(t)+2*t/math.sqrt(1-t)/(1+3*t)**1.5 for t in (u,v)]
            poly=lambda z:u*phi(u)+a*(z-u)+(b-a)*(z-u)**2/(2*(v-u))
            err=abs(poly(v)-v*phi(v))
            low=float(np.min(grid_F-poly(grid)))
            require(err<1.e-10 and low>=-1.e-10,"global lower support")
            val=law(m,k)[2]
            require(val>2*GAMMA*m,"strict improvement")
            worst=max(worst,abs(err))
            tests.append(dict(m=m,k=k,t1=u,t2=v,value=val,
                              tangent_error=float(err),grid_residual=low))
    return dict(number=len(tests),largest_contact_residual=worst,
                grid_size=len(grid),pairs=tests)


def poisson(y,r):
    return (1-r*r)/(1-2*r*np.cos(y)+r*r)


def torus_parameters(m,k,lam,t1=None):
    prob,v,target=law(m,k,t1)
    al,be=sorted(v)
    E=lam*(k-1)/4
    r=al+be-al*be*lam/E
    d=(r-al)*(be-r)
    h=be+min(al,be-r)/2
    l=(al+r-d/(h-r))/2
    require(al<l<r<be<h<al+be and d<(r-l)*(h-r)<2*d,"node interval")
    a0,a1=(l+h)/2,(h-l)/2
    s=(r-a0)/a1
    z2=s*s+d/a1**2
    rho=math.sqrt(2*z2-1)
    omega=(1+s/rho)/2

    def functions(y):
        psi = a0+a1*np.cos(y)
        W = E*(omega*poisson(y,rho)+(1-omega)*poisson(y-np.pi,rho))
        p = W*(al+be-psi)/(lam*al*be)
        G = W*(psi-al)*(psi-be)/(al*be)
        return p,W,G,-a1*np.sin(y)

    return functions,lam*(k-1),2*m/((1-m)*lam),target


def long_torus_parameters(sigma,P):
    E=sigma/4
    R=E*(1+4*VSTAR)*(P-2/sigma)/(2*VSTAR)
    rho=math.sqrt(R/(R+2))

    def functions(y):
        den=1-2*rho*np.cos(y)+rho*rho
        p=poisson(y,rho)
        dp=-2*rho*(1-rho*rho)*np.sin(y)/den**2
        return p,np.full_like(y,E),E*(p-1)/VSTAR,dp

    return functions,sigma,P,2/sigma+GAMMA*(P-2/sigma)


def torus_eval(ctor,lam,n):
    fun,sigma,P,bound=ctor
    h=2*np.pi/n
    p,W,*_=fun(h*np.arange(n))
    mid=(np.arange(n)+.5)*h
    dp=fun(mid)[3]
    # Integrate the zero-mean source by FFT on a finer periodic grid.
    nn=16*n
    source=fun(2*np.pi*np.arange(nn)/nn)[2]
    freq=np.fft.fftfreq(nn,1/nn)
    require(abs(np.mean(source))<1.e-10,"mean source")
    spec=np.fft.fft(source)
    spec[0]=0
    freq[0]=1
    prim=np.fft.ifft(spec/(1j*freq)).real
    c=-2*(prim[8::16]-prim[0])/dp
    require(min(np.min(p),np.min(W),np.min(c))>0,"ellipticity")
    D=np.diag(c+np.roll(c,1))
    rows=np.arange(n)
    D[rows,(rows+1)%n]=-c
    D[(rows+1)%n,rows]=-c
    H=D/(2*h*h)+lam*np.diag(p)
    v,R=eigh(H/np.sqrt(np.outer(W,W)),check_finite=True,driver="evd")
    require(v[0]>-1.e-7,"nonnegative transverse spectrum")
    mass=(R.T@(p/np.sqrt(W)))**2/n
    G=mass@(1/(4+v))
    computed=2*G/(1-lam*G)
    r=np.sqrt(1+v)
    response=(lam or 1.)*(mass@(1/(r*(1+r))))
    return dict(n=n,lam=lam,min_conductance=float(min(c)),
                sigma_target=sigma,sigma=float(4*np.mean(W)),
                P_target=P,P=float(computed),bound=bound,
                measured=float(response),error=float(response-bound),
                mass_error=float(abs(1-np.mean(p))))



def chain(p,d,J,eps,lam,integrate=True):
    """Compute directly from six vertices, all nine bonds, and two tilts."""
    prob=np.array([p,1-p])
    mu=np.repeat(prob/3,3)
    rates=np.zeros((6,6))
    for i in range(6):
        ring,v=divmod(i,3)
        for sign in (-1,1):
            rates[i,3*ring+(v+sign)%3]=d[ring]*(1+sign*eps)/(2*eps**2)
        rates[i,(i+3)%6]=J/prob[ring]
    F=mu[:,None]*rates
    require(np.max(np.abs(F.sum(0)-F.sum(1)))<2.e-8,"stationarity")
    G=np.zeros_like(F)
    orient=np.zeros_like(F)
    sigma=0.
    for i,j in zip(*np.nonzero(np.triu(F,1))):
        l,r=F[i,j],F[j,i]
        sigma+=(l-r)*np.log(l/r)
        v=np.zeros(6)
        v[i],v[j]=l,-r
        G+=np.outer(v,v)/(l+r)
        if i//3==j//3:
            orient[i,j]=np.sign(l-r)
            orient[j,i]=-orient[i,j]
    G+=lam*(np.diag(mu)-np.outer(mu,mu))/2
    P=mu@np.linalg.solve(G,mu)
    reduced=np.diag(prob*d)+(J+lam*p*(1-p))*np.array([[1,-1],[-1,1]])/2
    direct=prob@np.linalg.solve(reduced,prob)
    require(abs(P-direct)<2.e-8*P,"full and reduced precision")
    if not integrate:
        return P

    # Fold the Cauchy density over the common angular period. The
    # Poisson kernel on the circle is evaluated in cancellation-safe form.
    a=math.atanh(eps)
    diag=np.diag(F.sum(1)+lam*mu)
    Z=np.sqrt(F*F.T)

    def integrand(th):
        value=mu@np.linalg.solve(diag-Z*np.exp(1j*th*orient),mu)
        require(abs(value.imag)<1.e-8,"Hermitian form")
        return (value.real*math.sinh(a)/
                (2*math.pi*(math.sinh(a/2)**2+math.sin(th/2)**2)))

    res,err=quad(integrand,0,np.pi,epsabs=2.e-10,epsrel=2.e-10,
                 points=[u for u in (a,3*a,10*a) if u<np.pi],limit=180)
    require(err<1.e-7,"integral resolution")
    return dict(eps=eps,lam=lam,p=p,d=list(d),J=J,sigma=float(sigma),
                P=float(P),measured=float((lam or 1.)*res),
                integral_estimate=float(err))


def chain_zero(sigma,P,eps,q=None):
    require(sigma>0 and P>2/sigma and 0<eps<1,"positive admissible data")
    db=sigma*eps/(2*math.atanh(eps))
    if q is None:
        q=min(.15,.5/(1+(P*sigma/2-1)*(1+1/(4*VSTAR))))
    J=db*q*(1-q)/(2*VSTAR)
    gap=P-1/db
    require(gap>-1.e-12,"admissible bias")
    if abs(gap)<1.e-12:
        gap=0.
    p=q+math.sqrt(gap*(db*q*(1-q)+J/2))
    require(0<p<1,"positive triangle masses")
    d=np.array([db*q/p,db*(1-q)/(1-p)])
    data=chain(p,d,J,eps,0.)
    c=1/(2*VSTAR)
    slope=(2+c)*(1-1/math.sqrt(1+2*c+(eps*c)**2))/(2*c)
    exact=1/db+gap*slope
    data["bound"]=2/sigma+GAMMA*(P-2/sigma)
    data["exact"]=exact
    require(abs(exact-data["measured"])<1.e-8,"folded zero-cutoff integral")
    return data


def chain_finite(m,k,lam,eps,t1=None):
    """Realize a law at the bias-adjusted k by an explicit rotation."""
    k_eps=1+(k-1)*eps/math.atanh(eps)
    prob,v,auxiliary_target=law(m,k_eps,t1)
    c=1/(2*v)
    r0=np.sqrt(lam*prob/c)
    theta=math.atan(c[0]*r0[0]/(2*c[1]*r0[1]))
    sn,cs=math.sin(theta),math.cos(theta)
    rot=np.array([[cs,-sn],[sn,cs]])
    r=rot@r0
    S=rot@np.diag(c)@rot.T
    ps=r*(S@r)/lam
    J=-r[0]*r[1]*S[0,1]
    d=r*r/ps
    require(min(np.min(ps),J,np.min(d))>0 and abs(ps.sum()-1)<1.e-11,
            "rotated triangle data")
    data=chain(ps[0],d,J,eps,lam)
    exact=prob@(1-1/np.sqrt(1+2*c+(eps*c)**2))
    require(abs(exact-data["measured"])<1.e-8,"folded finite-cutoff integral")
    data["bound"]=law(m,k)[2] if t1 is None else float(phi(m))
    data["common_tangent_value_at_k_eps"]=auxiliary_target if t1 is None else None
    data["t1"]=float(1/(1+4*v[0]))
    data["k_eps"]=k_eps
    data["exact"]=float(exact)
    data["rotation"]=float(theta)
    return data


def solve_bias(sigma,P,tau):
    """Find the unique bias on the path in Eq. (S45), away from machine limits."""
    require(sigma>0 and P>2/sigma,"admissible sigma and P")
    base=2/sigma
    lower=base+GAMMA*(P-base)
    require(lower<tau<=P,"admissible tau for a finite jump chain")
    c=1/(2*VSTAR)

    def inverse_speed(b):
        return base*math.atanh(b)/b if b>0 else base

    def residual(b):
        slope=(2+c)*(1-1/math.sqrt(1+2*c+(b*c)**2))/(2*c)
        a=inverse_speed(b)
        return a+(P-a)*slope-tau

    edge=np.nextafter(1.,0.)
    require(inverse_speed(edge)>P,"requested bias too close to one for float64")
    endpoint=brentq(lambda b:inverse_speed(b)-P,0,edge,xtol=1.e-15)
    if tau==P:
        return endpoint
    return brentq(residual,0,endpoint,xtol=1.e-14)


def interval_tests(sigma,P):
    """Design targets inside the full interval independently in each class."""
    base=2/sigma
    E=sigma/4
    lower=base+GAMMA*(P-base)
    numerical=[]
    eps_star=solve_bias(sigma,P,P)
    # Finite Fourier cutoff for an analytic density. The discarded
    # coefficient mass is at most 2*rho^(2*(N+1))/(1-rho^2).
    rho=.68
    n=np.arange(1,101)
    mass=rho**(2*n)
    for theta in (.15,.50,.85,1.):
        target=lower+theta*(P-lower)
        eps=solve_bias(sigma,P,target)
        graph=chain_zero(sigma,P,eps)
        require(abs(graph["measured"]-target)<1.e-9,"interior jump target")
        require(abs(graph["sigma"]-sigma)+abs(graph["P"]-P)<2.e-8,
                "interior jump inputs")
        dz=4*theta*(P-base)
        dy=4*(1-theta)*(P-base)
        def extra(c):
            return float(4*np.sum(mass/(c*n**2/2+4*E)))
        cz=brentq(lambda c:extra(c)-dz,1.e-7,1.e6)
        shift=n*math.sqrt(cz/(2*E))
        def summand(y):
            return (2/(np.pi*(1+y*y))*float(mass@
                    (1/(1+(y+shift)**2)+1/(1+(y-shift)**2)))/E)
        tilted,err=quad(summand,0,np.inf,epsabs=2.e-11,epsrel=2.e-11,limit=400)
        require(abs(tilted-extra(cz))+err<1.e-8,"longitudinal Fourier modes")
        if dy>0:
            y=torus_eval(long_torus_parameters(sigma,base+dy),0.,512)
            py,tauy=y["P"],y["measured"]
        else:
            py=tauy=base
        mixedP=base+(extra(cz)+py-base)/4
        mixedTau=base+(tilted+tauy-base)/4
        require(abs(mixedTau-target)+abs(mixedP-P)<1.e-4,"mixed torus")
        numerical.append(dict(fraction=theta,target=target,jump=graph,
                              torus={"rho_z":rho,"c_z":cz,"delta_y":dy,
                                     "desired_delta_z":dz,"tilted_delta_z":tilted,
                                     "quadrature_estimate":err,"P":mixedP,
                                     "tau":mixedTau,"N_z":len(n),"N_y":512}))
    return dict(sigma=sigma,P=P,eps_star=eps_star,tests=numerical)


def parameter_tests():
    """Stress tests near the crossover, the precision boundary and small cutoff."""
    zrows,frows,small=[],[],[]
    for sig in (.25,4.,16.):
        for ratio in (1.001,1.1,2.,4.,7.):
            P=2*ratio/sig
            tau=2/sig+(1+GAMMA)*(P-2/sig)/2
            eps=solve_bias(sig,P,tau)
            g=chain_zero(sig,P,eps)
            err=max(abs(g["sigma"]/sig-1),abs(g["P"]/P-1),
                    abs(g["measured"]/tau-1))
            require(err<2.e-8,"zero-cutoff parameter sweep")
            zrows.append(dict(sigma=sig,P=P,tau=tau,eps=eps,max_rel_err=err))
    for m in (.02,.08,.5,.85,MSTAR-.001,MSTAR,.99):
        for ratio in (1.0002,1.05,8.):
            k=ratio/m
            t1=None if m<MSTAR else .25*min(.05,(1-m)/(k-1))
            g=chain_finite(m,k,1.,.006,t1)
            err=max(abs(g["sigma"]/(k-1)-1),abs(g["P"]*(1-m)/(2*m)-1),
                    abs(g["measured"]/g["exact"]-1))
            require(err<2.e-8,"positive-cutoff parameter sweep")
            require(g["measured"]>=g["bound"]-1.e-9,"parameter sweep bound")
            frows.append(dict(m=m,k=k,max_rel_err=err))
    sig,P=4.,.58
    lower=2/sig+GAMMA*(P-2/sig)
    for lam in (.1,.01,.001,1.e-4,1.e-5,1.e-6,1.e-7):
        m,k=lam*P/(2+lam*P),1+sig/lam
        t1,t2=contacts(m,k)
        val=law(m,k)[2]/lam
        small.append(dict(lam=lam,t1=t1,t2=t2,scaled_bound=val,
                          zero_limit=lower,abs_err=abs(val-lower)))
    require(small[-1]["abs_err"]<1.e-7,"zero-cutoff limit")
    return dict(zero=zrows,finite=frows,small_lam=small)


def run():
    report={"versions":{"python":sys.version.split()[0],"numpy":np.__version__,
                        "scipy":scipy.__version__,"sympy":sy.__version__}}
    report["identities"]=symbolic()
    print("Symbolic identities",len(report["identities"]))
    report["moments"]=support_tests()
    print("Supporting quadratics",report["moments"]["number"])
    sigma,P=4.,.58
    m,k,lam=.5,2.08,1.
    report["tori"]={}
    report["networks"]={}
    for name,ctor,rate in [("infinite",long_torus_parameters(sigma,P),0.),
                           ("finite",torus_parameters(m,k,lam),lam)]:
        series=[torus_eval(ctor,rate,n) for n in (64,128,256,512)]
        require(abs(series[-1]["error"])<3.e-4,"torus convergence")
        require(abs(series[-1]["error"])<abs(series[0]["error"])/20,"refinement")
        require(abs(series[-1]["P"]-series[-1]["P_target"])<6.e-4,
                "torus precision")
        report["tori"][name]=series
        print("Torus",name,*[(r["n"],r["measured"],r["bound"]) for r in series])

    for name in ("infinite","finite","limit"):
        if name=="infinite":
            series=[chain_zero(sigma,P,eps) for eps in (.16,.08,.04,.02)]
            want_s,want_p=sigma,P
        elif name=="finite":
            series=[chain_finite(m,k,lam,eps) for eps in (.16,.08,.04,.02)]
            want_s,want_p=lam*(k-1),2*m/((1-m)*lam)
        else:
            m1,k1=.94,1.2
            series=[chain_finite(m1,k1,lam,eps/4,t1=eps)
                    for eps in (.12,.06,.03,.015)]
            want_s,want_p=lam*(k1-1),2*m1/((1-m1)*lam)
        for row in series:
            row["sigma_target"]=want_s
            row["P_target"]=want_p
            require(abs(row["sigma"]-want_s)+abs(row["P"]-want_p)<2.e-7,
                    "prescribed parameters")
            require(row["measured"]>row["bound"]-1.e-9,"graph lower bound")
        require(abs(series[-1]["measured"]-series[-1]["bound"])
                <abs(series[0]["measured"]-series[0]["bound"])/4,
                "jump convergence")
        report["networks"][name]=series
        print("Jump",name,*[(r["eps"],r["measured"],r["bound"]) for r in series])
    report["interval"]=interval_tests(sigma,P)
    print("Interval tests (fraction, target, jump, torus)")
    for row in report["interval"]["tests"]:
        print(row["fraction"],row["target"],row["jump"]["measured"],
              row["torus"]["tau"])
    report["parameter_tests"]=parameter_tests()
    print("Parameter tests", {k:len(v) for k,v in report["parameter_tests"].items()})
    OUT.write_text(json.dumps(report,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    print("All checks passed")


if __name__=="__main__":
    run()
