"""Fixed-time prediction for a particle moving on the nonisothermal ring.

The Bayes probability is calculated from a tilted diffusion generator.
A reversible grid and a separate periodic spectral grid are provided.
"""
import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal
from scipy.special import roots_legendre, ndtr
from scipy.optimize import minimize_scalar
from limits import continuous, weak_gain
from optics import ratio


def profile(q, epsilon=.6):
    angle = 2*np.pi*q
    T = 1+epsilon*np.cos(angle)
    grad = -2*np.pi*epsilon*np.sin(angle)
    return T, grad*grad/T


def ring(a, budget, order=64, epsilon=.6):
    """KL rate relative to the complete phase space.

    budget = Lambda = a*sigma^2/m (the reciprocal precision per fast time,
    with position measured in units of sqrt(m)).
    """
    q = (np.arange(order)+.5)/(2*order)
    temp, j = profile(q, epsilon)
    weight = j/temp
    if a == 0.:
        fraction = continuous(budget/temp)
    elif budget == 0.:
        return ratio(a, 0.)
    else:
        fraction = np.array([ratio(a, np.sqrt(budget/(a*t))) for t in temp])
    return float(weight @ fraction/weight.sum())


def gain_limit(b, order=256, epsilon=.6):
    """Weak-budget prediction at a=b*sqrt(Lambda), b>0."""
    temp, j = profile((np.arange(order)+.5)/(2*order), epsilon)
    return float(j @ weak_gain(1+2/(temp*b*b))/j.sum())


def best_limit(epsilon=.6):
    sol = minimize_scalar(lambda b: -gain_limit(b, 256, epsilon),
                          bounds=(.1, 1.65), method="bounded", options={"xatol": 1e-11})
    if not sol.success:
        raise ArithmeticError("gain search failed")
    return sol.x, -sol.fun


def prediction(times, a=0., budget=0., size=256, quad=48, method="fd", epsilon=.6, multiplier=1.):
    """Bayes error via half-normal angular mixture and Feynman-Kac.

    size cells on [0,1/2] with reflecting ends. Reflection exploits even T.
    Times are strictly positive. 'cos' is cosine collocation.
    """
    times = np.asarray(times)
    n = size
    if n < 4 or np.any(times <= 0) or not (0 <= epsilon < 1):
        raise ValueError("invalid size, time or amplitude")
    q = (np.arange(n)+.5)/(2*n)
    T, j = profile(q, epsilon)
    if a == 0.:
        j *= continuous(budget/T)
    elif budget == 0.:
        j *= ratio(a, 0.)
    else:
        j *= np.array([ratio(a, np.sqrt(budget/(a*t))) for t in T])
    j *= multiplier
    rho = 1/T
    rho /= rho.sum()
    initial = np.sqrt(rho)
    if method == "fd":
        diag = -2*(2*n)**2*T
        diag[[0, -1]] /= 2
        off = (2*n)**2*np.sqrt(T[:-1]*T[1:])
    elif method == "cos":
        f = np.arange(n)*2*np.pi
        V = np.sqrt(2.*T[:, None]/n)*np.cos(q[:, None]*f)*f
        grid = -V @ V.T
    else:
        raise ValueError("method should be fd or cos")
    rate = .5*(rho @ j)
    error = np.zeros_like(times, float)
    u, weights = roots_legendre(quad)
    for x, w in zip(u, weights):
        potential = j/(8*np.sin(np.pi*(x+1)/4)**2)
        if method == "fd":
            eig, v = eigh_tridiagonal(diag-potential, off)
        else:
            eig, v = eigh(grid-np.diag(potential))
        if np.max(eig) > 5e-8:
            raise ArithmeticError("generator lost dissipativity")
        error += (w/4)*(np.exp(np.outer(times, eig)) @ ((v.T @ initial)**2))
    flat = ndtr(-np.sqrt(rate*times/2))
    return rate, error, flat
