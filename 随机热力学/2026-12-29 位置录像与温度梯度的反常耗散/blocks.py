"""A finite-camera implementation and independent Gaussian block calculations.

The sampler here has no access to velocity.  In brackets() the extra columns
are supplied only to the comparison experiment in the upper-bound proof.
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.special import roots_legendre
from optics import check, cross, observation_cov


def grid(a, n, order=12):
    u, w = roots_legendre(order)
    t = a*(np.arange(n)[:, None]+(1+u)/2)
    return t.ravel(), np.tile(w*a/2, n)


def projection(a, r, n, extra=False, order=12):
    """Y = differences of the n-1 interior frames, or the endpoint oracle.

    Return quadrature times, weights, predictor and the observed Gram matrix.
    For extra=True use differences with noiseless positions at both ends,
    then append the two endpoint velocities.
    """
    check(a, r)
    if n < 3:
        raise ValueError("at least three inter-frame gaps are required")
    t, w = grid(a, n, order)
    if extra:
        mat = observation_cov(a, r, n)
        mat[[0, -1], [0, -1]] -= r*r
        u = cross(a, np.array([[0.], [n*a]]), np.arange(n))
        end = np.exp(-np.abs(np.subtract.outer([0., n*a], [0., n*a])))
        mat = np.block([[mat, u.T], [u, end]])
        xy = np.column_stack([cross(a, t[:, None], np.arange(n)), np.exp(-t),
                              np.exp(t-n*a)])
    else:
        mat = observation_cov(a, r, n-2)
        xy = cross(a, t[:, None], np.arange(1, n-1))
    predictor = cho_solve(cho_factor(mat), xy.T).T
    return t, w, predictor, mat


def brackets(a, r, n, order=12):
    """All variances scaled by full infinite-window variance per time."""
    L = n*a
    _, w, f, mat = projection(a, r, n, False, order)
    V = w @ (((f @ mat) @ f.T)**3) @ w
    alpha = w @ ((f @ cross(a, 0., np.arange(1, n-1)))**3)
    gap = -np.expm1(-3*L)
    lower = 1.5*(V+2*alpha/3)**2/(L*(V+2*alpha**2/gap))
    _, w, f, mat = projection(a, r, n, True, order)
    upper = 1.5*(w @ (((f @ mat) @ f.T)**3) @ w)/L + gap/(3*L)
    return lower, upper, 1.5*V/L, alpha


def read_block(q, delta, sigma, a, bath, order=12):
    """One interior-frame statistic delta*g for a lifted noisy block.

    q is (n-1,d) with the endpoints omitted. bath(q) returns T and grad T
    for a position in the unit torus. The two frozen estimates are averaged.
    This reads a finite block. Only the ordered limits in the paper are sharp.
    """
    q = np.asarray(q, float)
    if q.ndim == 1:
        q = q[:, None]
    if q.ndim != 2 or len(q) < 2 or delta <= 0 or sigma < 0:
        raise ValueError("use at least two interior frames, delta>0, sigma>=0")
    d, n = q.shape[1], len(q)+1
    ans = 0.
    for anchor in (q[0], q[-1]):
        temp, gradient = bath(anchor % 1)
        if temp <= 0:
            raise ValueError("temperature must be positive")
        gradient = np.asarray(gradient, float).reshape(d)
        scale = delta*np.sqrt(temp)
        _, w, f, mat = projection(a, sigma/scale, n, False, order)
        mu = f @ (np.diff(q, axis=0)/scale)
        var = np.einsum("ij,ij->i", f @ mat, f)
        wick = np.einsum("ij,ij->i", mu, mu)-(d+2)*var
        ans -= delta*((w*wick) @ (mu @ gradient))/(4*np.sqrt(temp))
    return float(ans)


def read_movie(q, delta, sigma, a, bath, n, order=12):
    """Skip block boundaries. Ignore a final remainder of less than n gaps."""
    return sum(read_block(q[i+1:i+n], delta, sigma, a, bath, order)
               for i in range(0, len(q)-n, n))


def sinusoid(x):
    """A one-dimensional ring with amplitude 0.6."""
    phi = 2*np.pi*x[0]
    return 1+.6*np.cos(phi), np.array([-1.2*np.pi*np.sin(phi)])
