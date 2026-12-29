"""Harmonic work, in units kBT = mobility = 1.

A and B are the equilibrium stiffness and the prescribed final stiffness.
'order' always means the moment of exp(Delta F - W), never of W itself.
A floating-point routine must not be used to certify a zero eigenvalue.
"""
from dataclasses import dataclass

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag, eigh


def sym(x):
    return (x + x.T) * 0.5


def spd(x):
    v = np.atleast_2d(np.array(x, dtype=float))
    if v.shape[0] != v.shape[1] or not np.allclose(v, v.T, atol=1e-13, rtol=1e-13):
        raise ValueError("expected a symmetric matrix")
    v = sym(v)
    np.linalg.cholesky(v)
    return v


def eigmin(x):
    return np.linalg.eigvalsh(sym(x))[0]


def logdet(x):
    return 2 * np.log(np.diag(np.linalg.cholesky(sym(x)))).sum()


def inv(x):
    return sym(np.linalg.inv(x))


def critical_time(a, b, order=2.0):
    """The feasibility test for positive duration is STRICTLY T > return value."""
    if order <= 1:
        raise ValueError("p must exceed one")
    a, b = spd(a), spd(b)
    if a.shape != b.shape:
        raise ValueError("unequal dimensions")
    return -2 * eigmin(order * inv(a) - (order - 1) * inv(b))


def index(a, b, time):
    """Supremum over protocols of the moment index. Boundary moments diverge."""
    a, b = spd(a), spd(b)
    if a.shape != b.shape or time < 0:
        raise ValueError("unequal dimensions or negative time")
    if a.shape == (1, 1):
        x, y = a.item(), b.item()
        return (1+y*time/2)/(1-y/x) if x > y else np.inf
    m = eigh(inv(b) - inv(a), inv(b) + time / 2 * np.eye(len(b)),
             eigvals_only=True)[-1]
    return 1 / m if m > 0 else np.inf


@dataclass
class Optimum:
    a: np.ndarray
    b: np.ndarray
    time: float
    order: float
    h: np.ndarray
    P: np.ndarray
    log_moment: float

    def line(self, t):
        return np.eye(len(self.h)) + t * self.h

    def y(self, t):
        u = inv(self.line(t))
        return sym(u @ (self.a + 2 * self.order * t * self.h @ self.h) @ u)

    def k(self, t):
        """Interior values, so k(0) = K(0+) and k(T) = K(T-)."""
        u = inv(self.line(t))
        return sym(u @ (self.a - self.h + (2 * self.order - 1) * t * self.h @ self.h) @ u)

    def terminal_precision(self):
        u = inv(self.line(self.time))
        return sym(u @ self.P @ u)


def optimal(a, b, time, order=2.0, *, boundary=False):
    a, b = spd(a), spd(b)
    tau = critical_time(a, b, order)
    if time <= 0 or (not boundary and time <= tau):
        raise ValueError("requires T > 0 and T > Tc")
    if boundary and abs(tau-time) > 1e-10*(1+time):
        raise ValueError("boundary=True is for analytic continuation at Tc only")
    n, p, q = len(a), order, order - 1
    eye = np.eye(n)
    d = 2 * p / time
    c = a + d * eye
    l, v = eigh(c)
    sq = (v * np.sqrt(l)) @ v.T
    isq = (v / np.sqrt(l)) @ v.T
    r0 = p * b - q * inv(inv(a) + eye / d)
    r, v = eigh(sym(sq @ r0 @ sq))
    if boundary:
        r[np.abs(r) < 1e-11*(1+np.max(np.abs(r)))] = 0
        if r[0] != 0:
            raise ArithmeticError("unresolved endpoint")
    elif r[0] <= 0:
        raise ArithmeticError("too close to the moment boundary")
    w = 2 * r / (d + np.sqrt(d * d + 4 * p * r))
    u = sym(isq @ (v * (d + w)) @ v.T @ isq)
    line = inv(u)
    h = (line - eye) / time
    P = sym(sq @ (v * (w / (d + w))) @ v.T @ sq)
    log_m = (np.inf if boundary else
             0.5 * (p * logdet(b) - q * logdet(a) - logdet(P)) + p * logdet(line))
    return Optimum(a, b, time, order, h, P, log_m)


def scalar_slope(a, b, time, order):
    """Slope of L in one dimension. order=0 is the mean-work protocol."""
    if min(a, b, time) <= 0 or (order > 1 and time <= 2 * ((order - 1) / b - order / a)):
        raise ValueError("outside the domain")
    disc = 1 + 2 * (order * b - (order - 1) * a) * time + a * b * time**2
    return (a - b) / (1 + b * time + np.sqrt(disc))


def scalar_protocol(a, b, time, order):
    g = scalar_slope(a, b, time, order)
    return lambda t: (a - g + (2 * order - 1) * t * g**2) / (1 + g * t)**2


def mean_cost(a, b, segments):
    """Direct propagation of ordinary variance. Includes all endpoint jumps."""
    def rhs(t, y):
        k = float(control(t))
        return [2 * (1 - k * y[0]), k * (k * y[0] - 1)]

    # 1/2 int v dk = [kv/2] - 1/2 int k dv.
    y = np.array([1 / a, -0.5])
    for length, control in segments:
        ans = solve_ivp(rhs, (0, length), y, method="DOP853", atol=5e-14, rtol=3e-12)
        if not ans.success:
            raise ArithmeticError(ans.message)
        y = ans.y[:, -1]
    return 0.5 * b * y[0] + y[1] - 0.5 * np.log(b / a)


def propagate(a, b, segments, order=2.0):
    """Solve the reverse conditional equation in elapsed forward time.

    Segments are (length, K(local time)). Never normalize partial densities.
    Returns (log moment, minimum terminal precision, Y_T, c_T).
    A pole is reported separately from an indefinite terminal precision.
    """
    a, b = spd(a), spd(b)
    p, q, m = order, order - 1, len(a)
    if p <= 1:
        raise ValueError("p must exceed one")
    s = np.r_[a.ravel(), 0.]

    def rhs(t, y):
        k = np.atleast_2d(control(t))
        mat = sym(y[:-1].reshape(m, m))
        d = 2*p*k@k - (2*p - 1)*(k@mat + mat@k) + 2*q*mat@mat
        return np.r_[d.ravel(), q * np.trace(mat - k)]

    for length, control in segments:
        ans = solve_ivp(rhs, (0, length), s, method="DOP853", rtol=3e-12, atol=5e-14)
        if not ans.success:
            # A failed integrator is not a proof of divergence.
            raise ArithmeticError(ans.message)
        s = ans.y[:, -1]
    y = sym(s[:-1].reshape(m, m))
    precision = p * b - q * y
    margin = eigmin(precision)
    log_m = (0.5 * (p * logdet(b) - q * logdet(a) - logdet(precision))
             + s[-1]) if margin > 0 else np.inf
    return log_m, margin, y, s[-1]


def jump_spectrum(a, b, holds):
    """Independent check. Form the full forward covariance at every work jump.

    Each hold is (duration, stiffness). S is the quadratic form for -2W in
    standard normal coordinates. With no holds this is a single quench.
    """
    a, b = spd(a), spd(b)
    size = len(a)
    cov = inv(a)
    previous = a
    increments = []
    for tau, k in holds:
        k = spd(k)
        if tau <= 0 or k.shape != a.shape:
            raise ValueError("bad hold")
        increments.append(previous - k)
        previous = k
        lam, vec = eigh(k)
        f = (vec * np.exp(-tau * lam)) @ vec.T
        noise = (vec * (-np.expm1(-2 * tau * lam) / lam)) @ vec.T
        cross = cov[:, -size:] @ f.T
        last = f @ cross[-size:] + noise
        cov = np.block([[cov, cross], [cross.T, last]])
    increments.append(previous - b)
    l = np.linalg.cholesky(sym(cov))
    return np.linalg.eigvalsh(sym(l.T @ block_diag(*increments) @ l))


def jump_moment(a, b, holds, order=2.0):
    """Returns log M_p and smallest eigenvalue of I-pS."""
    lam = jump_spectrum(a, b, holds)
    margin = 1 - order * lam[-1]
    log_m = (order * (logdet(spd(b)) - logdet(spd(a))) -
             np.log1p(-order * lam).sum()) / 2 if margin > 0 else np.inf
    return log_m, margin
