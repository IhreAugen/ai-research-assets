#!/usr/bin/env python3
"""Reproducible CPU calculations for the blind sampling interval manuscript.

Run 'python arrow.py' for checks. Add '--figures' to regenerate plots,
'--simulate' for the independent exact-event validation, or '--all' for both.
No trajectory simulation is used for the analytical KL coefficients.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import argparse
import itertools
import math
import platform
from pathlib import Path

import numpy as np
import scipy
from scipy import linalg as la
from scipy.optimize import brentq, least_squares

OUT = Path(__file__).resolve().parent
K = 1.0
ALPHA = 6.0
BETA = 1.0
ROOT = brentq(lambda x: np.polyval([270, 810, 913, 579, -192], x), 0.0, 1.0,
              xtol=1e-15, rtol=1e-15)
BLIND = -math.log(ROOT)


def convolution(rates, t):
    """Causal convolution of exp(-rate*t), including repeated rates."""
    m = len(rates)
    H = -np.diag(np.array(rates, dtype=float)) + np.diag(np.ones(m-1), 1)
    return la.expm(H*t)[0, m-1]


def witness(t, k=K, a=ALPHA, b=BETA):
    """E[Y_0 Y_t^3 - Y_0^3 Y_t]. Use b=None for a two-state telegraph."""
    if b is None:
        return (12*a/((a+k)*(a+3*k))
                * convolution([a, k, 3*k, a+2*k], t))
    rs = [a, 3*k, a+2*k, b+k]
    return (6 / ((a+k)*(a+3*k)*(b+2*k))
            * ((a*b+8*a*k-3*b*k)*convolution(rs, t)
               + 2*a*b*(b+k-a)*convolution(rs+[k], t)))


def fast_w(t):
    x = np.exp(-np.asarray(t))
    return x*(1-x)**3*np.polyval([270, 810, 913, 579, -192], x)/8820


def pair_kl8(t, k=K, a=ALPHA, b=BETA, D=1.0, tau2=0.0):
    """Coefficient of nu^8 for the KL of a single pair in thermal + iid noise."""
    variance = D/k + tau2
    rho = (D/k)*math.exp(-k*t)/variance
    return witness(t,k,a,b)**2*(1+rho**2)/(6*variance**4*(1-rho**2)**3)


def polynomial_basis(k=K, a=ALPHA, b=BETA, degree=4):
    """Backward generator on y^p h_j(v), h_j=1, v, v^2-1 (if present)."""
    if b is None:
        rates = (0, a)
        v_times = ((1,), (0,))
    else:
        if b <= 0 or a < b/2:
            raise ValueError("Need b>0 and a>=b/2 for the paused model.")
        rates = (0, a, b)
        v_times = ((1,), (0,2), (1,))
    basis = [(p,j) for p in range(degree+1) for j in range(len(rates))
             if p+j <= degree]
    d = len(basis)
    L = np.zeros((d,d))
    Y = np.zeros_like(L)
    pi = np.zeros(d)
    pi[0] = 1
    for col,(p,j) in enumerate(basis):
        decay = p*k + rates[j]
        L[col,col] = -decay
        if p:
            for target in v_times[j]:
                i = basis.index((p-1,target))
                L[i,col] = p
                pi[col] += p*pi[i]/decay
        if p+j < degree:
            Y[basis.index((p+1,j)),col] = 1
    return L, Y, pi


def pair_moments(t,k=K,a=ALPHA,b=BETA,degree=4):
    """Matrix E[Y(0)^i Y(t)^j] for i+j<=degree, elsewhere nan."""
    L,Y,pi = polynomial_basis(k,a,b,degree)
    P = la.expm(L*t)
    T = [np.linalg.matrix_power(Y,m) for m in range(degree+1)]
    return np.array([[(pi@T[i]@P@T[j])[0] if i+j<=degree else np.nan
                      for j in range(degree+1)] for i in range(degree+1)])


def pair_coefficient(t, order=4, k=K,a=ALPHA,b=BETA,D=1.0,tau2=0.0):
    """Valid if lower moments agree under time reversal. At BLIND use order=6."""
    M = pair_moments(t,k,a,b,order)
    u = np.array([M[order-j,j]-M[j,order-j] for j in range(order+1)])
    cov = np.array([[D/k+tau2,D/k*np.exp(-k*t)],
                    [D/k*np.exp(-k*t),D/k+tau2]])
    Q = la.inv(cov)
    idx = np.array(list(itertools.product(range(2),repeat=order)))
    A = u[idx.sum(axis=1)]
    Qn = Q
    for _ in range(order-1):
        Qn = np.kron(Qn,Q)
    return (A@Qn@A)/(2*math.factorial(order))


def compositions(n):
    for first in range(1,n+1):
        if first == n:
            yield (first,)
        else:
            for tail in compositions(n-first):
                yield (first,)+tail


def movie_kl8(t, k=K, a=ALPHA, b=BETA, D=1.0, split=False):
    """Exact algebraic sum over all gap lengths for the nu^8 rate per time.

    Stationary, scalar and sign symmetric. The fourth cumulant difference
    equals the fourth moment difference. Each ordered composition of four
    gives the multiplicities of the distinct innovation times. A gap of
    zero means contiguous innovations. The tensor-product sum includes
    arbitrary longer gaps; no time-window cutoff is fitted.
    """
    L,Y,pi = polynomial_basis(k,a,b)
    d = len(pi)
    one = np.eye(d)[:,0]
    P = la.expm(L*t)
    Pi = np.outer(one,pi)
    rho = np.exp(-k*t)
    scale = np.sqrt(-np.expm1(-2*k*t)*D/k)
    T = [np.linalg.matrix_power(Y,m) for m in range(4)]
    plus, minus = {}, {}
    # One distinct time repeated four times gives zero by stationarity
    # of the original one-point law only if innovations have equal fourth
    # moments. In general it is computed separately below.
    for m in range(1,4):
        plus[m] = sum(math.comb(m,j)*(-rho)**(m-j)*(T[m-j]@P@T[j])
                      for j in range(m+1))/scale**m
        minus[m] = sum(math.comb(m,j)*(-rho)**j*(T[m-j]@P@T[j])
                       for j in range(m+1)).T/scale**m
    # E[(Y_1-rho Y_0)^4 - (Y_0-rho Y_1)^4] = -4 rho(1-rho^2) W.
    # The n=4 contribution uses exactly 4! in the denominator.
    W = witness(t,k,a,b)
    same = (-4*rho*(1-rho*rho)*W/scale**4)**2/(48*t)
    contributions = {s: 0.0 for s in compositions(4) if len(s)>1}
    choices = [(pi,plus,P,Pi,one), (one,minus,P.T,Pi.T,pi)]
    for i,j,weight in [(0,0,1),(1,1,1),(0,1,-2)]:
        l,A,P1,C1,r = choices[i]
        ll,B,P2,C2,rr = choices[j]
        left,right = np.kron(l,ll), np.kron(r,rr)
        drive = {m: np.kron(A[m],B[m]) for m in (1,2,3)}
        kernel = np.eye(d*d)-np.kron(P1-C1,P2-C2)
        # Sum (P1^g-C1) tensor (P2^g-C2) over g>=0.
        gaps = la.solve(kernel,np.kron(np.eye(d)-C1,np.eye(d)-C2))
        for s in contributions:
            v = left@drive[s[0]]
            for m in s[1:]:
                v = v@gaps@drive[m]
            contributions[s] += weight*(v@right)/(2*t*math.prod(
                math.factorial(m) for m in s))
    contributions[(4,)] = same
    return contributions if split else sum(contributions.values())


def direct_movie_kl8(t, cutoff, k=K, a=ALPHA, b=BETA, D=1.0):
    """Independent finite-window check using Y moments and the OU precision."""
    L,Y,pi = polynomial_basis(k,a,b)
    P = la.expm(t*L)
    PP = [np.linalg.matrix_power(P,i) for i in range(cutoff)]
    rho = np.exp(-k*t)
    N = cutoff
    tab = np.zeros((N,N,N,N))
    cache = {}
    for ix in np.ndindex(tab.shape):
        x1,x2,x3,x4 = sorted(ix)
        key = (x2-x1,x3-x2,x4-x3)
        if key not in cache:
            i,j,l = key
            cache[key] = (pi@Y@PP[i]@Y@PP[j]@Y@PP[l]@Y)[0]
        tab[ix] = cache[key]
    A = tab-tab[::-1,::-1,::-1,::-1]
    Q = ((1+rho**2)*np.eye(N)-rho*(np.eye(N,k=1)+np.eye(N,k=-1)))
    Q[0,0]=Q[-1,-1]=1.0
    Q *= k/(D*(1-rho*rho))
    B = np.einsum("ia,jb,kc,ld,abcd->ijkl",Q,Q,Q,Q,A,optimize=True)
    return np.sum(A*B)/48


def telegraph_quantities(k,a,t,nu=1.0):
    """Return [C40,C31,C22,C13] cumulants for the two-state process."""
    G = -6*nu**4/(k*(a+k)**2*(a+3*k))
    E = convolution([a,k],t)
    g,h = math.exp(-k*t)+k*E, math.sqrt(a*k)*E
    J = witness(t,k,a,None)*nu**4/(-G)
    return G*np.array([1,g,g*g+h*h/3,g-J])


def fit_telegraph(four,t):
    """Noiseless inversion or illustrative bounded least-squares estimator.

    Assumes central, stationary fourth cumulants. This fit infers the
    recording direction first and then fits unlabeled rates with the
    signed witness included. The bounds and starts are numerical choices.
    """
    G, F31, F22, F13 = four
    if G >= 0:
        raise ValueError("Telegraph identification needs a resolved negative C40.")
    direction = 1 if F13 > F31 else -1
    if direction < 0:
        F31, F13 = F13, F31
    target = np.array([F31,F22,F13])/G
    def residual(logrates):
        k,a = np.exp(logrates)/t
        c = telegraph_quantities(k,a,t)
        return c[1:]/c[0]-target
    fits = [least_squares(residual, x0, bounds=(-6.,6.), ftol=1e-13,
                          gtol=1e-13, xtol=1e-13) for x0 in
            [(-1.5,1.),(1.,-1.5),(0.,0.),(1.,1.),(-1.,-1.)]]
    best = min(fits,key=lambda f:f.cost)
    k,a = np.exp(best.x)/t
    nu = (-G*k*(a+k)**2*(a+3*k)/6)**0.25
    return np.array([k,a,nu,direction],float)


def symbolic_proofs():
    import sympy as sp
    from functools import lru_cache
    print(f"SymPy {sp.__version__}")
    s,x = sp.symbols("s x")
    a,b,k = sp.symbols("a b k",positive=True)
    def resolvents(A,B,K):
        vt = ((1,), (0,2), (1,)) if B is not None else ((1,), (0,))
        rates = (0,A,B)
        @lru_cache(None)
        def mu(n,h):
            if n==0:
                return sp.Integer(h==0)
            return sp.factor(n*sum(mu(n-1,j) for j in vt[h])/(n*K+rates[h]))
        @lru_cache(None)
        def corr(m,n,h=0):
            initial = mu(m+n,h)
            if n:
                initial += n*sum(corr(m,n-1,j) for j in vt[h])
            return sp.factor(initial/(s+n*K+rates[h]))
        return mu,corr
    _,C = resolvents(a,b,k)
    W = C(1,3)-C(3,1)
    n1 = a*b+8*a*k-3*b*k
    n0 = 2*a*b*(b+k-a)
    formula = 6*(n1*(s+k)+n0)/((a+k)*(a+3*k)*(b+2*k)
                                  *(a+s)*(k+s)*(3*k+s)*(a+2*k+s)*(b+k+s))
    assert sp.factor(W-formula)==0
    _,C = resolvents(a,None,k)
    assert sp.factor(C(1,3)-C(3,1)-12*a/((a+k)*(a+3*k)
                     *(a+s)*(k+s)*(3*k+s)*(a+2*k+s)))==0
    print("Laplace identities, paused and two-state: exact")
    _,C = resolvents(6,1,1)
    def inverse(u):
        u = sp.factor(u)
        roots = sp.roots(sp.denom(u),s)
        assert sum(roots.values())==sp.degree(sp.denom(u),s)
        assert all(m==1 and r<0 for r,m in roots.items())
        return sp.factor(sum(sp.cancel(u*(s-r)).subs(s,r)*x**(-r)
                             for r in roots))
    W4 = inverse(C(1,3)-C(3,1))
    W42 = inverse(C(2,4)-C(4,2))
    w4 = x*(1-x)**3*(270*x**4+810*x**3+913*x**2+579*x-192)/8820
    w42 = x*(1-x)**3*(783*x**5+2349*x**4+2728*x**3
                        +1920*x**2-75*x+55)/20790
    assert sp.factor(W4-w4)==0 and sp.factor(W42-w42)==0
    assert 75**2-4*1920*55 < 0
    print("W4 =", W4)
    print("W24 =", W42)
    # Independently evaluate the continuous-limit resolvent by exact arithmetic.
    def continuous(A,B,K):
        rates = (0,A) if B is None else (0,A,B)
        vt = ((1,), (0,)) if B is None else ((1,), (0,2), (1,))
        basis = [(p,j) for p in range(5) for j in range(len(rates)) if p+j<=4]
        d = len(basis)
        L,Y,V = [sp.zeros(d) for _ in range(3)]
        pi = sp.zeros(1,d)
        pi[0,0] = 1
        for col,(p,j) in enumerate(basis):
            L[col,col] = -p*K-rates[j]
            if p:
                for h in vt[j]:
                    i = basis.index((p-1,h))
                    L[i,col] = p
                    pi[0,col] += p*pi[0,i]/(p*K+rates[j])
            if p+j<4:
                for h in vt[j]:
                    V[basis.index((p,h)),col]=1
                Y[basis.index((p+1,j)),col]=1
        def I(M,r):
            v = M[:,0]
            for z in [A,r,A]:
                v = (M*((z*sp.eye(d)-L).inv()*v)).applyfunc(sp.factor)
            return sp.factor((pi*v)[0])
        def diff(r):
            return I(2*K*Y-V,r)-I(V,r)
        return sp.factor((2*diff(2*A)-(0 if B is None else diff(B)))/16)
    c2 = continuous(a,None,k)
    c3 = continuous(sp.Integer(6),sp.Integer(1),sp.Integer(1))
    assert sp.factor(c2-a*k/(4*(a+k)**3*(a+3*k)**2))==0
    assert c3==sp.Rational(28841,341397504)
    print("Dense-sampling limits (D=1), two-state and paused:",c2,c3)


def check():
    print(f"Python {platform.python_version()}, NumPy {np.__version__}, "
          f"SciPy {scipy.__version__}")
    symbolic_proofs()
    print(f"x*={ROOT:.15f}, Delta*={BLIND:.15f}")
    print(f"W4(2 Delta*)={fast_w(2*BLIND):.12g}")
    M = pair_moments(BLIND,degree=6)
    print(f"W24(Delta*)={M[2,4]-M[4,2]:.12g}")
    c6 = pair_coefficient(BLIND,6)
    dW = -ROOT**2*(1-ROOT)**3*np.polyval([1080,2430,1826,579],ROOT)/8820
    cdetune = dW*dW*(1+ROOT**2)/(6*(1-ROOT**2)**3)
    print(f"Pair coefficient at Delta*+u nu^2 (D=1): "
          f"{c6:.12g} + {cdetune:.12g} u^2")
    assert c6>0 and abs(witness(BLIND))<1e-15
    print("D=kappa=beta=1, alpha=6. Coefficients per unit time.")
    print(f"{'lag':>16} {'pair/lag':>14} {'movie':>14} {'pair share':>14}")
    for t in [.005,.02,.1,.5,1,BLIND,2,2*BLIND,5]:
        c = movie_kl8(t)
        p = pair_kl8(t)/t
        if t==BLIND:
            p = 0.0
        assert -1e-13<=p<=c+1e-13
        print(f"{t:16.10g} {p:14.7g} {c:14.7g} {p/c:14.7g}")
    c = movie_kl8(BLIND)
    assert abs(movie_kl8(.005)*341397504/28841-1)<.001
    for a in [1.,3.,5.]:
        cp = a/(4*(a+1)**3*(a+3)**2)
        assert abs(movie_kl8(.005,a=a,b=None)/cp-1)<.001
    print("Window increments (independent precision-tensor method):")
    previous = 0
    for n in range(2,12):
        value = direct_movie_kl8(BLIND,n)
        inc = (value-previous)/BLIND
        print(f"N={n:2d}   increment={inc:.11g}")
        assert inc<=c+2.e-14
        previous = value
    assert abs(inc-c)<1e-13
    # Number of model/lag checks includes repeated poles.
    count = 0
    for k,a,b in [(1.,6.,1.),(2.,1.,None),(1.,1.,None),(1.,3.,None),
                  (1.,1.,2.),(1.,2.,1.),(1.,4.,.6),(.6,3.,.3)]:
        for t in [.05,.7,BLIND,2.1,4.8]:
            M = pair_moments(t,k,a,b)
            assert abs(M[1,3]-M[3,1]-witness(t,k,a,b))<5e-13
            if (k,a,b)==(1.,6.,1.):
                assert abs(fast_w(t)-witness(t,k,a,b))<4.e-15
            assert abs(pair_kl8(t,k,a,b)-pair_coefficient(t,4,k,a,b))<2e-12
            count += 1
    print(f"Independent moment/precision checks at {count} parameter points: pass")
    for k,a,t in [(.9,3.6,.95),(2.,.8,.7),(1.,1.,1.),(1.1,1.15,.75)]:
        y = telegraph_quantities(k,a,t,nu=1.7)
        fit = fit_telegraph(y,t)
        reverse = fit_telegraph(y[[0,3,2,1]],t)
        assert np.max(np.abs(fit-[k,a,1.7,1]))<2.e-7
        assert np.max(np.abs(reverse-[k,a,1.7,-1]))<2.e-7
    print("Noiseless two-state inverse in both time orders, including resonance: pass")


def _advance(rng, y, state, dt, k, a, b):
    """Independent exponential dwell times, exact OU relaxation between jumps."""
    active = np.arange(len(y))
    rem = np.full(len(y),dt,dtype=float)
    amplitude = 1.0 if b is None else np.sqrt(2.)
    while len(active):
        v = state[active]
        if b is None:
            rate = a/2.
        else:
            rate = np.where(v==0,b/2.,(2*a+b)/4.)
        dwell = rng.exponential(size=len(active))/rate
        delta = np.minimum(rem,dwell)
        y[active] += (amplitude*v/k-y[active])*(-np.expm1(-k*delta))
        keep = dwell < rem
        active, rem = active[keep], rem[keep]-dwell[keep]
        z = state[active]
        if b is None:
            state[active] = -z
        else:
            U = rng.random(len(active))
            state[active] = np.where(z==0, np.where(U<.5,-1,1),
                                     np.where(U<2*b/(2*a+b),0,-z))


def _records(rng,N,times,k,a,b,nu,D,tau2):
    y = np.zeros(N)
    if b is None:
        state = rng.choice([-1.,1.],size=N)
    else:
        state = rng.choice([-1.,0.,1.],size=N,p=[.25,.5,.25])
    _advance(rng,y,state,22/k,k,a,b)
    thermal = np.sqrt(D/k)*rng.normal(size=N)
    t0 = 0.0
    for t in np.r_[0.0,times]:
        if t>0:
            dt = t-t0
            _advance(rng,y,state,dt,k,a,b)
            rho = np.exp(-k*dt)
            thermal = rho*thermal + np.sqrt((1-rho*rho)*D/k)*rng.normal(size=N)
        yield nu*y + thermal + np.sqrt(tau2)*rng.normal(size=N)
        t0=t


def simulate(batch=32768, blocks=512, seed=2749168):
    """Validation with independent paths. Different delays share initial data."""
    rng = np.random.default_rng(seed)
    times = np.array([.18,.4,.58,.85,1.,1.22,BLIND,1.78,2.15,2*BLIND,3.45])
    acc = np.zeros((len(times),2))
    w24 = np.zeros(2)
    for _ in range(blocks):
        samples = _records(rng,batch,times,1.,6.,1.,1.,.012,.004)
        x = next(samples)
        for i,y in enumerate(samples):
            raw = x*y*(y*y-x*x)
            acc[i] += [np.sum(raw),raw@raw]
            if times[i]==BLIND:
                raw6 = x*y*raw
                w24 += [np.sum(raw6), raw6@raw6]
    N = batch*blocks
    def summary(A):
        mean = A[...,0]/N
        return mean, np.sqrt((A[...,1]/N-mean**2)/(N-1))
    mean,err = summary(acc)
    val,stderr = summary(w24)
    vals = np.stack([times,fast_w(times),mean,err],axis=1)
    print(f"Independent trajectories: n={N}, batch={batch}, seed={seed}, "
          "burn-in=22/kappa")
    print("Paused model: kappa=beta=nu=1, alpha=6, D=0.012, tau^2=0.004.")
    print("lag                predicted W4  simulated W4  standard error   z")
    for t,w,e,se in vals:
        print(f"{t:17.12g} {w:13.6g} {e:13.6g} {se:13.5g} {(e-w)/se:8.3f}")
    print(f"W24 at Delta*: simulation {val:.9g}, standard error {stderr:.7g}.")
    np.savetxt(OUT/"events.csv",vals,delimiter=",",fmt="%.15g",
               header="lag,exact_W4,estimated_W4,standard_error",comments="")
    t,k,a,nu,D,tau2=.95,.9,3.6,1.7,.055,.01
    moments = np.zeros(7)
    for _ in range(blocks):
        x,y = _records(rng,batch,[t],k,a,None,nu,D,tau2)
        # E[X]=0 known. Pool both marginal moments by stationarity.
        moments += np.array([np.sum(z) for z in
                             [(x*x+y*y)/2, x*y, (x**4+y**4)/2,
                              x**3*y,x*x*y*y,x*y**3,x*y*(y*y-x*x)]])
    v,c,x4,m31,m22,m13,fw = moments/N
    G = x4-3*v**2
    F = np.array([G,m31-3*v*c,m22-v**2-2*c*c,m13-3*v*c])
    kh,ah,nuh,direction = fit_telegraph(F,t)
    g = telegraph_quantities(kh,ah,t)
    active_var = nuh**2/(kh*(ah+kh))
    Dh = kh*(c-active_var*g[1]/g[0])*np.exp(kh*t)
    tau2h = v-active_var-Dh/kh
    print("Two-state inverse, lag=0.95. True kappa, alpha, |nu|, D, tau^2:")
    print(k,a,nu,D,tau2)
    print("Sample fit (no tuning using the true rates):")
    print(" ".join(f"{x:.6g}" for x in (kh,ah,nuh,Dh,tau2h)))
    print(f"Direction estimate {direction:+.0f}, observed W4={fw:.8g}.")


def pair_hermite_grid(t, order=24, nodes=40, k=K, a=ALPHA, b=BETA,
                      D=1.0, tau2=0.0):
    """Deterministic finite-amplitude quadrature for the two-frame KL.

    Returns a function of nu. The two truncations are checked numerically,
    not used as rigorous error bounds. Restrict to the reported amplitudes.
    """
    from scipy.special import eval_hermitenorm, roots_hermitenorm
    M = pair_moments(t,k,a,b,order)
    v,c = D/k+tau2, D/k*math.exp(-k*t)
    h,j = (v+c)**(-.5), (v-c)**(-.5)
    x,y = (h+j)*.5,(h-j)*.5
    coeff = np.zeros((order+1,order+1))
    # Symmetric whitening commutes with swapping the frames.
    for n in range(0,order+1,2):
        raw = np.array([M[p,n-p] for p in range(n+1)])
        raw[0]=raw[-1]  # exact by stationarity
        for r in range(n+1):
            l = n-r
            first = [math.comb(r,p)*x**p*y**(r-p) for p in range(r+1)]
            second = [math.comb(l,p)*y**p*x**(l-p) for p in range(l+1)]
            coeff[r,l] = np.convolve(first,second)@raw/(
                math.factorial(r)*math.factorial(l))
    z,w = roots_hermitenorm(nodes)
    w /= np.sqrt(2*np.pi)
    H = eval_hermitenorm(np.arange(order+1)[None,:],z[:,None])
    def pair_kl(nu):
        weighted = H*nu**np.arange(order+1)
        S = weighted@((coeff+coeff.T)*.5)@weighted.T
        A = weighted@((coeff-coeff.T)*.5)@weighted.T
        if not np.all(S>np.abs(A)):
            raise ValueError("Increase expansion order or reduce amplitude.")
        return float(w@(2*A*np.arctanh(A/S))@w)
    return pair_kl


def validate_quadrature():
    nu = np.geomspace(.01,.4,29)
    records = []
    print("Deterministic pair KL (Hermite order 24, 40 nodes per axis).")
    for lag in [.60,BLIND,2*BLIND]:
        est = pair_hermite_grid(lag)
        finer = pair_hermite_grid(lag,32,60)
        values = np.array([est(u) for u in nu])
        vals2 = np.array([finer(u) for u in nu])
        rel = np.max(np.abs(values/vals2-1))
        power = 12 if lag==BLIND else 8
        coefficient = pair_coefficient(lag,6 if power==12 else 4)
        slope = np.polyfit(np.log(nu[:6]),np.log(values[:6]),1)[0]
        print(f"Delta={lag:.10g}  slope={slope:.8f}  max refinement change={rel:.4g}"
              f"  ratio at nu=.01={values[0]/(coefficient*nu[0]**power):.9g}")
        assert abs(slope-power)<.01 and rel<1.e-5
        for u,v,refined in zip(nu,values,vals2):
            records.append([lag,u,v,refined,power,coefficient*u**power])
    np.savetxt(OUT/"pairs.csv",np.array(records),delimiter=",",fmt="%.15g",
               header="lag,nu,KL_order24_nodes40,KL_order32_nodes60,power,leading_term",
               comments="")


def exposure_operators(window, k=K,a=ALPHA,b=BETA):
    """Feynman-Kac moment insertions for a centered rectangular shutter."""
    L,Y,pi = polynomial_basis(k,a,b)
    d = len(pi)
    block = np.kron(np.eye(4),window*L)+np.kron(np.eye(4,k=1),Y)
    val = la.expm(block)
    A = val[:d,d:2*d]
    B = 6*val[:d,3*d:]
    return lambda t:(pi@(A@la.expm(L*(t-window))@B
                         -B@la.expm(L*(t-window))@A))[0]


def shutter_check():
    x = ROOT
    dW = -x*x*(1-x)**3*np.polyval([1080,2430,1826,579],x)/8820
    correction = -x*(x-1)**2*np.polyval([2295,4590,3112,1634,156,78],x)/17640
    slope = -correction/dW
    print(f"Shutter displacement coefficient = {slope:.12g}")
    print("Exposure    blind lag        (lag - Delta*)/exposure^2")
    for h in [.1,.05,.02,.01,.005,.002]:
        shifted = brentq(exposure_operators(h),1.1,1.9,xtol=1.e-14)
        ratio = (shifted-BLIND)/h**2
        print(f"{h:9.5g}   {shifted:.12f}   {ratio:.9g}")
    assert abs(ratio-slope)<0.003


def critical_lag(a,b,k=1.):
    """Positive zero in the paused model. Work after removing exp(-k t)."""
    if a<=b+k:
        return math.inf
    rates = [a-k,2*k,a+k,b]
    def numerator(t):
        return ((a*b+8*a*k-3*b*k)*convolution(rates,t)
                + 2*a*b*(b+k-a)*convolution(rates+[0],t))
    hi = 1./k
    while numerator(hi)>0:
        hi*=2
    return brentq(numerator,1e-8/k,hi)


def figures():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import MultipleLocator
    plt.rcParams.update({
        "font.family":"DejaVu Sans", "mathtext.fontset":"dejavusans",
        "font.size":9.0,"axes.labelsize":9.5, "axes.titlesize":10,
        "axes.spines.right":False,"axes.spines.top":False,"axes.linewidth":.65,
        "xtick.labelsize":8,"ytick.labelsize":8,"axes.labelcolor":"#223845",
        "text.color":"#162f3e","xtick.color":"#415863","ytick.color":"#415863",
        "xtick.major.width":.6,"ytick.major.width":.6,"legend.fontsize":8,
        "legend.frameon":False, "lines.linewidth":1.6, "pdf.fonttype":42,
        "savefig.facecolor":"white", "axes.edgecolor":"#80919b",
        "pdf.use14corefonts":False,
    })
    teal = "#007975"
    rust = "#b2394a"
    blue = "#304c94"
    yellow = "#a66307"
    gray = "#7e919a"

    def grid(ax,title):
        ax.set_title(title,loc="left",fontweight="bold",pad=7)
        ax.grid(axis="y",color="#e2e9ed",linewidth=.6,zorder=-2)
        ax.set_axisbelow(True)

    def save(fig,name):
        fig.savefig(OUT/(name+".pdf"),metadata={"CreationDate":None})
        fig.savefig(OUT/(name+".png"),dpi=240)
        plt.close(fig)

    fig,axes = plt.subplots(2,2,figsize=(7.35,5.45))
    fig.subplots_adjust(left=.091,right=.98,bottom=.09,top=.937,wspace=.36,hspace=.53)
    ax = axes[0,0]
    grid(ax,"(a)  Fourth-order time asymmetry")
    xx = np.linspace(.0,3.65,401)
    data = np.loadtxt(OUT/"events.csv",delimiter=",",skiprows=1)
    ax.axhline(0,c=gray,lw=.75)
    ax.axvline(BLIND,ls=":",c=gray,lw=.9)
    ax.plot(xx,fast_w(xx)*1.e3,c=teal,label="Exact")
    ax.errorbar(data[:,0],data[:,2]*1.e3,yerr=2*data[:,3]*1.e3,
                fmt="o",mfc="white",mec=rust,mew=.9,ms=3.3,ecolor=rust,
                elinewidth=.8,capsize=1.8,label="Simulation")
    ax.annotate(r"$\Delta_*$",(BLIND,.03),(BLIND+.1,1.05),
                arrowprops=dict(arrowstyle="-",color=gray,lw=.8))
    ax.set(xlim=(0,3.65),ylim=(-1.43,3.58),xlabel=r"Lag $\Delta$",
           ylabel=r"$10^3\,W(\Delta)$")
    ax.xaxis.set_major_locator(MultipleLocator(1))
    ax.legend(loc="upper right",borderpad=.1)

    ax = axes[0,1]
    grid(ax,"(b)  Pair information at weak drive")
    data = np.loadtxt(OUT/"pairs.csv",delimiter=",",skiprows=1)
    for j,(lag,c,label) in enumerate([(.60,teal,r"$\Delta=0.60$"),
                                    (BLIND,rust,r"$\Delta=\Delta_*$")]):
        tab = data[np.abs(data[:,0]-lag)<1e-8]
        ax.loglog(tab[:,1],tab[:,5],c=c,lw=1.4)
        ax.loglog(tab[::3,1],tab[::3,2],"o",ms=3.4,mfc="white",
                  mec=c,mew=.95,label=label)
    ax.text(.026,8.e-16,r"$\nu^8$",color=teal,fontsize=10)
    ax.text(.12,2.e-21,r"$\nu^{12}$",color=rust,fontsize=10)
    ax.set(xlim=(.008,.53),ylim=(1e-32,1.e-8),xlabel=r"Drive $\nu$",
           ylabel=r"Pair divergence $D_2$")
    ax.set_yticks([1e-30,1e-25,1e-20,1e-15,1e-10])
    ax.legend(loc="upper left",borderpad=.1)

    ax = axes[1,0]
    grid(ax,"(c)  Information retained per new frame")
    tt = np.unique(np.r_[np.linspace(.025,3.65,126),BLIND])
    rates = []
    for t in tt:
        C = movie_kl8(t)
        K2 = pair_kl8(t)
        if t==BLIND:
            K2=0.
        K3 = direct_movie_kl8(t,3)
        rates.append([t,C,K2/t,(K3-K2)/t])
    rates = np.array(rates)
    np.savetxt(OUT/"rates.csv",rates,fmt="%.15g",delimiter=",",
               header="lag,movie_KL8_rate,two_frame_increment,three_frame_increment",
               comments="")
    ax.axvline(BLIND,ls=":",c=gray,lw=.9)
    ax.plot(tt,rates[:,3]/rates[:,1],c=blue,label="Three frames")
    ax.plot(tt,rates[:,2]/rates[:,1],c=teal,label="Two frames")
    point = rates[np.argmin(abs(tt-BLIND))]
    frac = point[3]/point[1]
    print(f"Three-frame fraction at Delta* = {frac:.9g}")
    ax.plot(BLIND,frac,"o",c=blue,ms=4)
    ax.plot(BLIND,0.,"o",c=teal,ms=4)
    ax.text(BLIND-.29,.779,f"{100*frac:.1f}%",color=blue,fontsize=8)
    ax.text(BLIND-.36,.01,r"$\Delta_*$",color=gray)
    ax.set(xlim=(0,3.65),ylim=(-.045,1.063),xlabel=r"Lag $\Delta$",
           ylabel=r"Fraction of leading rate")
    ax.xaxis.set_major_locator(MultipleLocator(1))
    ax.legend(loc="lower right",borderpad=.1)

    ax = axes[1,1]
    grid(ax,"(d)  Blind interval near the threshold")
    eps = np.geomspace(.015,10,70)
    for b,c in [(.5,teal),(1.,blue),(3.,yellow)]:
        y = [critical_lag(b+1+d,b) for d in eps]
        ax.semilogx(eps,y,c=c,label=rf"$\beta={b:g}$")
    ax.plot(4.,BLIND,"o",ms=4,c=rust)
    ax.annotate("Example",(4.,BLIND),(1.7,7.55),
                arrowprops=dict(arrowstyle="-",color=rust,lw=.8),
                color=rust,fontsize=8)
    ax.set(xlim=(.015,10),ylim=(0,16.5),xlabel=r"Distance $\alpha-\beta-\kappa$",
           ylabel=r"Blind interval $\Delta_*$")
    ax.legend(loc="upper right",borderpad=.1)
    save(fig,"blind")

    fig,axes = plt.subplots(1,2,figsize=(7.35,2.76))
    fig.subplots_adjust(left=.088,right=.98,bottom=.18,top=.877,wspace=.32)
    ax = axes[0]
    grid(ax,"(a)  Two rates without labels")
    u = np.geomspace(.0002,60,1000)
    for c,gamma in [(gray,2.),(teal,2.5),(blue,4.),(yellow,6.)]:
        r = (gamma+np.sqrt(gamma**2-4))/2
        if r==1:
            g,h = (1+u)*np.exp(-u), u*np.exp(-u)
        else:
            h = (np.exp(-u/r)-np.exp(-r*u))/(r-1/r)
            g = np.exp(-u/r)+h/r
        ax.plot(g,h,c=c,label=rf"$\gamma={gamma:g}$")
    k,a,t = .9,3.6,.95
    h = np.sqrt(k*a)*convolution([k,a],t)
    g = np.exp(-k*t)+h*np.sqrt(k/a)
    ax.plot(g,h,"o",c=rust,ms=4.1)
    ax.set(xlim=(0,1.),ylim=(0,.49),xlabel=r"$g=C_{31}/C_{40}$",ylabel=r"$h$")
    ax.legend(ncol=2,loc="upper center",borderpad=.2,columnspacing=.95,
              handlelength=1.4)
    ax=axes[1]
    grid(ax,"(b)  Assigning the trap rate")
    tgrid = np.linspace(.0,4.,200)
    for kk,aa,c in [(k,a,teal),(a,k,blue)]:
        U = lambda s: witness(s,kk,aa,None)/(-telegraph_quantities(kk,aa,s)[0])
        J = [U(s) for s in tgrid]
        ax.plot(tgrid,J,c=c,label=rf"$\kappa={kk:g},\;\alpha={aa:g}$")
        ax.plot(t,U(t),"o",c=c,ms=4)
    ax.axvline(t,c=gray,ls=":",lw=.85)
    ax.set(xlim=(0,4.),ylim=(0,.34),xlabel=r"Lag $\Delta$",
           ylabel=r"$J=(C_{13}-C_{31})/(-C_{40})$")
    ax.legend(loc="upper right",borderpad=.2)
    save(fig,"inverse")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figures",action="store_true")
    parser.add_argument("--simulate",action="store_true")
    parser.add_argument("--all",action="store_true")
    args = parser.parse_args()
    check()
    validate_quadrature()
    shutter_check()
    if args.simulate or args.all:
        simulate()
    if args.figures or args.all:
        if not (OUT/"events.csv").exists():
            parser.error("Run --all once to create the independent event data.")
        figures()
