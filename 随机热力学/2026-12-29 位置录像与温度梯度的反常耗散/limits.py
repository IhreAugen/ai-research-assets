"""Closed and reduced formulas for the limiting camera channels.

All spectral densities use R(t)=exp(-|t|) and angular frequency.
"""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import roots_legendre


CLEAN = np.sqrt(3.)/10-9/200
DENSE = 63/2**(13/4)


def continuous(lam, loss=False):
    """F_c at lambda=a*r^2, in a form stable at either endpoint."""
    scalar = np.ndim(lam) == 0
    u = np.atleast_1d(np.asarray(lam, dtype=float))
    if np.any(np.isnan(u) | (u < 0)):
        raise ValueError("nonnegative intensity required")
    t = np.zeros_like(u)
    t[u > 0] = 2*np.sqrt(2.)/np.sqrt(u[u > 0])
    w = t/(np.sqrt(1+t)+1)
    s = w+1
    d = s*s*(5*s*s-1)*(s*s+4*s+7)*(2*s*s+2*s-1)
    if loss:
        out = np.polyval([315, 188, -518, 48, 139, -28], s)/d
        out[u == 0] = 0.
    else:
        out = w*w*np.polyval([10, 130, 733, 1953, 2376, 1152, 144], w)/d
        out[u == 0] = 1.
    return float(out.item()) if scalar else out


def slope(lam):
    """Derivative of the continuous information fraction, lam positive."""
    if not (0 < lam < np.inf):
        raise ValueError("positive finite intensity required")
    s = np.sqrt(1+2*np.sqrt(2/lam))
    w = 2*np.sqrt(2/lam)/(s+1)
    p = np.polyval([9450, 48470, 83215, 21223, -91949, -67853, 23965,
                    20893, -4913, -1421, 392], s)
    d = s**3*((5*s*s-1)*(s*s+4*s+7)*(2*s*s+2*s-1))**2
    return -np.sqrt(2/lam)*w*p/(2*s*lam*d)


def threshold(target):
    if not 0 < target < 1:
        raise ValueError("target should be interior")
    return np.exp(brentq(lambda x: continuous(np.exp(x))-target, -75, 75, xtol=1e-14))


def cubic_loss(kappa):
    """Limit of (1-F)/a^3 with r^2 = kappa*a^3, including kappa=0.

    The integrand is expressed with nonnegative denominators at the origin.
    """
    if not (0 <= kappa < np.inf):
        raise ValueError("finite kappa >= 0 required")

    def integrand(t):
        w = np.sin(t/2)**2
        k = kappa
        return (14400*k*k*w*w*(3-2*w)+1200*k*(2*w-3)**2
                +45-20*w-12*w*w)/(300*(24*k*w*w+3-2*w)**2)

    val, err = quad(integrand, 0., np.pi, epsabs=2e-14, epsrel=4e-13,
                    points=[min(1., (1+kappa)**(-0.25))])
    if err > 2e-11*(1+abs(val)):
        raise ArithmeticError("integral")
    return 4.5*val/np.pi


def slow(kappa):
    """Large-period equivalent of a^2 F for kappa = r^2/a."""
    b = np.sqrt(1+2*np.asarray(kappa))
    return 12*(b*b+3)/(b*b*(3*b*b+1))

def folded(a, r, n=80, aliases=8):
    """Third-order alias sum with shifted quadrature, independent of optics.py.

    Three equal offsets add to an integer, avoiding zero frequency.
    Each integration variable and the closing frequency range over [-pi,pi).
    n and aliases independently control two approximations.
    """
    if n < 4 or n % 2 or aliases < 1 or a <= 0 or r < 0:
        raise ValueError("expected n even >=4, aliases >=1, a>0 and r>=0")
    # Use an offset of 1/3 bin for all three grids. Then z index = -i-j-1 mod n.
    idx = np.arange(n)
    m = int(aliases)
    j = np.arange(-m, m+1)
    w = (2*np.pi/a)*(((idx[:, None]+1/3)/n-0.5)+j)
    p = 2/(1+w*w)
    angle = (2*np.pi)*((idx+1/3)/n-0.5)
    alias_energy = a*a/(2*np.sin(angle/2)**2) - (
        a*np.sinh(a)/(np.cosh(a)-np.cos(angle)))
    b = (p/w)/np.sqrt(a*r*r+alias_energy[:, None])
    # For i,j,k in 0,...,n-1 the sum i+j+k+1 must be 3n/2 modulo n.
    i1 = idx[:, None]
    i2 = idx[None, :]
    i3 = (3*n//2-i1-i2-1) % n
    h = (i1+i2+i3+1-3*n//2)//n
    out = np.zeros((n, n))
    for k in range(-2*m, 2*m+1):
        js = j[np.abs(k-j) <= m]
        groups = b[:, js+m] @ b[:, k-js+m].T
        last = -k-h
        out += groups*np.where(abs(last) <= m,
                               b[i3, np.clip(last+m, 0, 2*m)], 0.)
    return 1.5*np.mean(out**2)/a**2


def wrapped_information(sigma, n=128):
    """Fisher information for one wrapped normal location in turns.

    Real-space images for sharp peaks, then Fourier modes near uniformity.
    """
    if sigma == 0:
        return np.inf
    if not (0 < sigma < np.inf):
        raise ValueError("finite sigma >= 0 required")
    if sigma < .03:
        # Relative wrap correction below double precision at this cutoff.
        return 1/sigma**2
    u, w = roots_legendre(n)
    x = (u+1)[:, None]/4
    if sigma < .19:
        z = x+np.arange(-4, 5)
        a = np.exp(-.5*(z/sigma)**2)/(sigma*np.sqrt(2*np.pi))
        p, dp = a.sum(axis=1), (-z*a).sum(axis=1)/sigma**2
    else:
        f = 2*np.pi*np.arange(1, 20)
        a = 2*np.exp(-.5*(sigma*f)**2)
        p, dp = 1+np.cos(x*f) @ a, -np.sin(x*f) @ (f*a)
    return float(w @ (dp*dp/p))/2


def clean_to_dense(kappa):
    """Closed version of cubic_loss."""
    x = np.sqrt((1+24*np.asarray(kappa))/3)
    p = np.polyval([4725, 4725, -315, -1175, -192, -36, -16], x)
    return np.sqrt(6)*p/(1600*x**3*(3*x+2)**1.5)


def weak_gain(x):
    """F/F_c in the limit lambda large with x=1+2*lambda/a^2."""
    x = np.asarray(x)
    return 1+(5*x-9)/(x*(3*x+1))


BEST_X = (9+4*np.sqrt(6))/5
BEST_SPACING = np.sqrt(2/(BEST_X-1))
BEST_GAIN = weak_gain(BEST_X)
