"""Large-sample constants and two independent finite-sample quadratures.

For a two-dimensional quench with K_final/K_initial=m, the normalized
weight is Pareto(m,rho), rho=1/(1-m). We integrate its *exact* Laplace
transform. No rare-event fit or simulation enters the comparison.
"""
from math import exp, log, pi, sqrt, sin
import mpmath as mp
import numpy as np
from scipy.special import digamma, gamma


def scalar_residue(a, b, time):
    rho = (1+b*time/2)/(1-b/a)
    xf = (rho-1)/(rho*b)
    return rho, (b/a)**(rho/2)*(a*xf)**(rho-1)*sqrt(a*rho*xf/(1+b*time/2))


def constants(rho, multiplicity, residue):
    h = multiplicity / 2
    c = residue/(rho*gamma(h))
    if rho < 2:
        bias = pi*c/abs(sin(pi*rho))
        mse = 2*bias*(digamma(rho)+np.euler_gamma)
    elif rho == 2:
        bias, mse = c/h, 2*c/h
    else:
        raise ValueError("use half the variance and the variance when rho>2")
    return c, bias, mse


def scale(rho, multiplicity, n):
    h = multiplicity / 2
    if rho < 2:
        return exp((1-rho)*log(n))*log(n)**(h-1)
    if rho == 2:
        return log(n)**h/n
    return 1/n


def _laplace_pareto(t, rho):
    """phi(t) = rho*(m*t)**rho*Gamma(-rho,m*t), via stable recurrences."""
    x = (rho-1)*t/rho
    if rho == 2:
        return (1-x)*mp.exp(-x)+x*x*mp.e1(x)
    if rho == mp.mpf(3)/2:
        return (1-2*x)*mp.exp(-x) + 2*x*mp.sqrt(mp.pi*x)*mp.erfc(mp.sqrt(x))
    if rho == 3:
        return (1-x/2+x*x/2)*mp.exp(-x)-x**3/2*mp.e1(x)
    raise ValueError("use rho=1.5, 2, 3")


def pareto_errors(rho, n, mesh=0.25):
    """Mellin identity at zero, trapezoidal rule in u=log(t)."""
    with mp.workdps(58):
        rho = mp.mpf(rho)
        b, m = [], []
        for i in range(int(-40/mesh), int(6/mesh)+1):
            u = mp.mpf(i)*mesh
            s = mp.exp(u)
            value = _laplace_pareto(s/n, rho)
            delta = mp.exp(-s) * mp.expm1(n*mp.log(value)+s)
            b.append(delta)
            m.append(2*(mp.euler+u)*delta)
        return float(mesh*mp.fsum(b)), float(mesh*mp.fsum(m))


def pareto_pair(rho):
    """N=2 from the independent minimum and gap of two exponentials."""
    with mp.workdps(40):
        rho = mp.mpf(rho)
        base = mp.log((rho-1)/rho)
        # If Z_i=m*exp(E_i/rho), the minimum has rate 2 and the gap rate 1.
        def f(z):
            return base + mp.log((1+mp.exp(z/rho))/2) + 1/(2*rho)
        first = mp.quad(lambda z: f(z)*mp.exp(-z), [0, 1, 8, mp.inf])
        sec = mp.quad(lambda z: f(z)**2*mp.exp(-z), [0, 1, 8, mp.inf])
        return float(-first), float(sec+1/(4*rho*rho))


def compare():
    for rho in (1.5, 2, 3):
        m = (rho-1)/rho
        if rho <= 2:
            _, b0, s0 = constants(rho, 2, rho*m**rho)
        else:
            s0 = m*m*rho/(rho-2)-1
            b0 = s0/2
        for n in (1, 2, 10, 10**2, 10**4, 10**8, 10**12, 10**16):
            b, s = pareto_errors(rho, n, 0.125)
            b1, s1 = pareto_errors(rho, n, 0.25)
            if n == 1:
                b1 = -log(m)-1/rho
                s1 = b1*b1+1/rho**2
            if n == 2:
                b1, s1 = pareto_pair(rho)
            err = max(abs(b1/b-1), abs(s1/s-1))
            assert err < 1e-9 and b > 0 and s > b*b
            factor = scale(rho, 2, n) if n > 1 else np.nan
            yield dict(rho=rho, N=n, m=m, bias=b, mse=s, relative_check=err,
                       comparison="single" if n == 1 else "pair" if n == 2 else "half_mesh",
                       bias_coefficient=b0, mse_coefficient=s0,
                       bias_ratio=b/(factor*b0) if n > 1 else None,
                       mse_ratio=s/(factor*s0) if n > 1 else None)
