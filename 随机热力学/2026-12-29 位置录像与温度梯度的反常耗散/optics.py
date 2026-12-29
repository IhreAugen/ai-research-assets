"""Projection of the kinetic heat current on noisy position differences.

All inputs are dimensionless. a = frame period / momentum relaxation time.
r = rms position error per coordinate / local inertial length.
The OU process used below has covariance exp(-|s-t|).
"""
from functools import lru_cache
import numpy as np
from scipy.special import roots_legendre


def check(a, r):
    if not (np.isfinite(a) and a > 0 and np.isfinite(r) and r >= 0):
        raise ValueError("use finite a>0, r>=0")


def shape(a, t):
    """Basis (1, even, odd) on the interval 0<=t<=a."""
    t = np.asarray(t)
    s = t - a/2
    if a < 60:
        b = np.sinh(s/2)/np.sinh(a/4)
        c = np.sinh(s)/np.sinh(a/2)
        return np.stack((np.ones_like(s), b*b, c), axis=-1)
    u, v = np.exp(-t), np.exp(t-a)
    return np.stack((np.ones_like(s),
                     (u+v-2*np.exp(-a/2))/np.expm1(-a/2)**2,
                     (v-u)/(-np.expm1(-a))), axis=-1)


@lru_cache(maxsize=64)
def cubic(a, quadrature=44):
    """Normalized cell integral of the outer cube. Split off boundary layers."""
    u, w = roots_legendre(quadrature)
    x = [0., a]
    if a > 32:
        x = [0., 8., a/2, a-8., a]
    if a > 112:
        x = [0., 8., 52., a-52., a-8., a]
    total = np.zeros((3, 3, 3))
    for l, h in zip(x, x[1:]):
        t = l+(h-l)*(u+1)/2
        b = shape(a, t)
        total += np.einsum("i,ij,ik,il->jkl", w*((h-l)/(2*a)), b, b, b)
    odd = (np.indices(total.shape) == 2).sum(axis=0) % 2
    total[odd.astype(bool)] = 0.
    total[0, 0, 0] = 1.
    return total


def gap(a):
    """a-2*tanh(a/2), without the cancellation at short periods."""
    if a >= 0.07:
        return a - 2*np.tanh(a/2)
    x = a*a
    return a*x*(1/12+x*(-1/120+x*(17/20160+x*(-31/362880+
               x*(691/79833600-x*5461/6227020800)))))


def spectral(a, r, theta):
    """v and D for Cov(u(t),Y_j) and Cov(Y_0,Y_j), Fourier sign +."""
    check(a, r)
    theta = np.asarray(theta)
    z = np.exp(-a)
    dif = -np.expm1(-a)
    root = np.exp(-a/2)
    hh = np.expm1(-a/2)**2
    t = 2*np.sin(theta/2)**2
    denom = dif*dif + 2*z*t
    power = 2*((1-t/2)*(a*dif**2) + t/2*((1+z)**2*gap(a)))/denom + 2*r*r*t
    v = np.stack([2*(dif**2-root*hh*t)/denom,
                  -hh*(1+z)*t/denom,
                  1j*dif**2*np.sin(theta)/denom], axis=-1)
    return v, power


def project(a, r=0., count=512):
    """Periodized matrix coefficients of the smoothed velocity covariance."""
    if count < 4 or count % 2:
        raise ValueError("use an even lattice size")
    theta = 2*np.pi*np.fft.rfftfreq(count)
    v, d = spectral(a, r, theta)
    mat = v[:, :, None]*v[:, None, :].conj()/d[:, None, None]
    return np.fft.irfft(mat, n=count, axis=0)


def contraction(M, tensor):
    """One value for each cell offset. Repeated indices are summed."""
    tmp = np.einsum("ijk,nia->najk", tensor, M, optimize=True)
    tmp = np.einsum("najk,njb->nabk", tmp, M)
    tmp = np.einsum("nabk,nkc->nabc", tmp, M)
    return np.einsum("nabc,abc->n", tmp, tensor)


def ratio(a, r=0., count=None, quadrature=44):
    """Large-block information fraction. Numerical values are not enclosures."""
    check(a, r)
    if count is None:
        # The two slow lengths in cells are 1/a and r/sqrt(a).
        count = 1 << int(np.ceil(np.log2(max(128., 42./a, 46*r/np.sqrt(a)))))
    M = project(a, r, count)
    return 1.5*a*np.sum(contraction(M, cubic(a, quadrature)))


def observation_cov(a, r, n):
    """Ordinary matrix, n successive differences with independent frame errors."""
    check(a, r)
    k = np.abs(np.subtract.outer(np.arange(n), np.arange(n)))
    u = -np.expm1(-a)
    return np.where(k == 0, 2*(a-u)+2*r*r,
                    u*u*np.exp(-a*np.maximum(0, k-1))-r*r*(k == 1))


def cross(a, t, j):
    """Covariance of unit-variance velocity at t with displacement in cell j."""
    left = j*a
    right = left+a
    inner = (t >= left) & (t <= right)
    # Clamp before exponentiation to avoid overflow on inactive branches.
    return np.where(inner, -np.expm1(np.minimum(left-t, 0))-np.expm1(np.minimum(t-right, 0)),
                    -np.expm1(-a)*np.exp(-np.maximum(np.maximum(left-t, t-right), 0)))


def kernel(a, r=0., radius=3, count=512):
    """Filter weights. For cell zero the coefficient of Y_j is shape(t) @ F[j]."""
    theta = 2*np.pi*np.fft.rfftfreq(count)
    v, d = spectral(a, r, theta)
    fil = np.fft.irfft(v/d[:, None], n=count, axis=0)
    # np.irfft uses exp(+ij theta), so coefficient at j is stored at -j.
    j = np.arange(-radius, radius+1)
    return j, fil[-j % count]
