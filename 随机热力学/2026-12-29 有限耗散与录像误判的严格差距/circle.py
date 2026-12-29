"""Lifted periodic clocks. Floquet sum, inverse Laplace and smooth tests.

The finite phase sums below are checks in floating point. For rigorous
bounds use certify.py. All reported B values equal twice the Bayes risk.
"""
from math import exp, pi, sqrt, tanh
import numpy as np
from mpmath import mp
from scipy.linalg import eigvalsh
from scipy.optimize import brentq
from scipy.special import roots_legendre
from bounds import root

CONFIG = {1:0.890,2:0.495,4:0.196,6:0.112}

def rates(m,p,n,jmax):
    """Eigenvalues on an offset quadrature grid. One row per band."""
    z=root(1+(m-1)/p**2)
    b=1-p
    d=z*p
    c=np.cos(np.pi*(2*np.arange(n)+1)/n)
    if p==1:
        l=2*(1+exp(-2*z)-2*c*exp(-z))/d/(-np.expm1(-2*z))
        return z,l[None,:]
    if not (0<p<1 and d*z>4*b):
        raise ValueError('The simple root intervals require p*z^2 > 4*(1-p).')
    lo=np.full_like(c,1.e-12)
    hi=np.ones_like(c)
    for _ in range(56):
        k=(lo+hi)/2
        h=np.exp(-k*z)
        rho=(1+h*h-2*c*h)/(-np.expm1(-2*k*z))
        neg=k*k+2*b*k*rho/d<1
        lo=np.where(neg,k,lo)
        hi=np.where(neg,hi,k)
    eig=2*k*rho/d
    if jmax==0:
        return z,eig[None,:]
    j=np.arange(1,jmax+1)[:,None]
    lo=j*np.pi/z+np.zeros_like(c)
    hi=lo+np.pi/z
    for _ in range(55):
        t=(lo+hi)/2
        mask=((-1.)**j)*(np.cos(z*t)-d*(1+t*t)*np.sin(z*t)/(2*b*t)-c)>0
        lo=np.where(mask,t,lo)
        hi=np.where(mask,hi,t)
    return z,np.vstack((eig,(1+t*t)/b))

def score(a,m,p,n=40,jmax=64):
    z,l=rates(m,p,n,jmax)
    b=2*np.exp(-a*l)/(z*l)
    return b.mean(axis=1)

def invert(a,m,p,dps=35):
    """Laplace transform from the transfer matrix, no band roots."""
    with mp.workdps(dps):
        p=mp.mpf(str(p))
        z=mp.findroot(lambda z:z/mp.tanh(z)-(1+(m-1)/p**2),
                      root(1+(m-1)/float(p)**2))
        d=z*p
        b=1-p
        def lap(s):
            k=mp.sqrt(1+b*s)
            ch=mp.cosh(k*z)
            sh=mp.sinh(k*z)
            f=ch+d*s*sh/(2*k)
            df=b*z*sh/(2*k)+(d/(2*k)-d*s*b/(4*k**3))*sh+d*s*b*z*ch/(4*k**2)
            return (1-2*df/(z*f*mp.sqrt(1-1/f**2)))/s
        return float(mp.invertlaplace(lap,a,method='dehoog'))

def density_clock(z,eps,N):
    """Gauss integration of a compact smooth bump, normalized to mass one."""
    x,w=roots_legendre(N)
    x=eps*x
    w=w*np.exp(-1/(1-(x/eps)**2))
    w=w/w.sum()
    # Integrate the Lipschitz Green kernel over each half of the square.
    t,v=roots_legendre(N)
    t=t[:,None]
    v=v[:,None]
    Z=(1+t)*(x+eps)/2-eps
    den=np.exp(-1/(1-(Z/eps)**2))
    dist=x-Z
    K=z*(np.exp(-2*dist)+np.exp(-2*(z-dist)))/(-np.expm1(-2*z))-1
    C=np.sum((x+eps)*v*den*K*w)/np.sum((x+eps)*v*den*w)
    return x,w,C

def smooth(a,m,p,eps,N):
    """Independent quadrature. Direct diagonalization of the Green kernel.

    A fixed base quadrature for the uniform component and a concentrated
    one for the bump approximate a continuous density. We combine them
    before diagonalizing. The rigorous controls in certify.py need no mesh.
    """
    z=root(1+(m-1)/p**2)
    x,w,C=density_clock(z,eps,N)
    pe=sqrt((m-1)/C)
    assert p<pe<1 and pe-p<sqrt((m-1)/((m-1)/p**2-4*z*eps))-p
    # Half-shifted uniform grid, separate bump nodes. Move by z/2 so all
    # differences are below z and no node crosses a period endpoint.
    L=N*2
    pts=np.r_[z*(np.arange(L)+.5)/L,x+z/2]
    masses=np.r_[np.full(L,(1-pe)*z/L),pe*z*w]
    delta=pts[:,None]-pts[None,:]
    rootm=np.sqrt(masses)
    dist=np.abs(delta)
    wexp=np.exp(-dist)
    wfar=np.exp(-(z-dist))
    # G is summed from the two geometric series of the free line kernel.
    vals=[]
    Q=12
    for j in range(Q):
        phase=np.exp(1j*pi*(j+.5)/Q)
        g=(wexp/(1-exp(-z)/phase)+wfar*phase/(1-exp(-z)*phase))/2
        g=np.where(delta<0,np.conj(g),g)
        assert np.max(abs(g-g.T.conj()))<2.e-13
        lif=eigvalsh(g*rootm[None,:]*rootm[:,None],check_finite=True)
        assert lif.min()>-5.e-11
        lif=lif[lif>1.e-14]
        vals.append(2/z*sum(lif*np.exp(-a/lif)))
    return pe, float(np.mean(vals))
