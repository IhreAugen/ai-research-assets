"""Equilibrium relaxation modes, discrete work projection and the continuous optimum."""
import numpy as np
from scipy.linalg import solve, cholesky
from scipy.optimize import brentq

def C(t, rate, mass):
    return np.exp(-np.abs(np.asarray(t))[..., None]*rate)@mass


def covs(rate, mass, gaps, clocks, delay, noise=0., early=0.):
    obs = np.r_[0., gaps]
    P = C(obs[:, None]-obs, rate, mass)
    P[0, 0] += noise
    P[1:, 1:] += np.diag(np.broadcast_to(early, len(gaps)))
    times = np.array(clocks)
    b = -np.diff(np.exp(-np.outer(rate, times)), axis=1)
    K = np.exp(-np.outer(obs+delay, rate))@(mass[:, None]*b)
    H = np.diff(np.diff(C(times[:, None]-times, rate, mass), axis=0), axis=1)
    return P, K, H


def compress(P, K, H):
    """Whitening and optimal amplitudes. Observations index the rows of K."""
    phi = solve(cholesky(P, lower=True), K)
    A = solve(cholesky(H, lower=True), phi.T).T
    L = solve(H, solve(P, K, assume_a="pos").T, assume_a="pos")
    return np.sum(A*A)/2, L, np.linalg.svd(A, compute_uv=False)


def history(rate, mass, gaps, times, delay, noise=0., early=0.):
    P, K, H = covs(rate, mass, gaps, times, delay, noise, early)
    O = P[1:, :1]/P[0, 0]
    S = P[1:, 1:]-O@P[:1, 1:]
    B = K[1:, :]-O@K[:1]
    gain, L, sig = compress(S, B, H)
    recent, L0, _ = compress(P[:1, :1], K[:1], H)
    full, Lf, _ = compress(P, K, H)
    assert abs(full-recent-gain) < 2e-10
    return dict(total=full, recent=recent, gain=gain, rule=Lf, reduced=L0, spectrum=sig, residual=B,
                S=S, H=H, K=K, O=O, P=P)


def integral_exp(g, T):
    return T if g == 0 else -np.expm1(-g*T)/g


class Optimal:
    """Solve the finite exponential mixture in a basis of real decaying functions."""
    def __init__(self, rate, mass, gaps, delay, T, noise=0., early=0., previous_only=False):
        self.T = T
        self.rate = rate = np.asarray(rate, dtype=float)
        self.mass = mass = np.asarray(mass, dtype=float)
        assert min(rate)>0 and np.all(np.diff(rate)>0) and min(mass)>0
        P, K, H = covs(rate, mass, gaps, [0., T], delay, noise, early)
        obs = np.r_[0., gaps]
        y = np.exp(-np.outer(rate, obs+delay))
        if previous_only:
            w = P[1:, :1]/P[0,0]
            y = y[:,1:]-y[:, :1]@w.T
            P = P[1:,1:]-w@P[:1,1:]
        self.P = P
        # Columns are the predicted free mean in standard normal coordinates.
        self.B = solve(cholesky(P, lower=True), y.T).T
        self.signal = self.B*mass[:, None]
        self.modes = len(rate)

        def resolvent(x):
            return np.sum(mass*rate/((rate-x)*(rate+x)))

        roots = np.array([brentq(resolvent, np.nextafter(i, j), np.nextafter(j, i),
                                 xtol=5e-15) for i, j in zip(rate, rate[1:])])
        self.beta = beta = np.r_[0., roots, -roots]
        self.f0 = np.exp(np.minimum(0., beta*T))
        self.fT = np.exp(np.minimum(0., -beta*T))
        m = len(rate)
        A = np.zeros((2*m+1, 2*m+1))
        A[:m, 0] = 1
        A[m:2*m, 1] = 1
        A[:m, 2:] = -self.f0[None, :]/(rate[:, None]-beta)
        A[m:2*m, 2:] = -self.fT[None, :]/(rate[:, None]+beta)
        A[-1, :2] = 1
        A[-1, 2:] = [integral_exp(abs(x), T) for x in beta]
        h = np.zeros((2*m+1, P.shape[0]))
        h[:m] = self.B
        self.coeff = np.linalg.solve(A, h)
        self.error = np.max(abs(A@self.coeff-h))
        self.condition = np.linalg.cond(A)
        self.constant = 2*(mass/rate).sum()*self.coeff[2]
        self.atoms, self.g = self.coeff[:2], self.coeff[2:]
        self.free = np.vstack([self.signal.sum(axis=0), np.exp(-rate*T)@self.signal])
        self.value = .5*np.sum(self.free*self.atoms)
        cross = np.zeros((len(rate), len(beta)))
        for i, l in enumerate(rate):
            for j, v in enumerate(beta):
                if v >= 0:
                    cross[i,j] = integral_exp(l+v, T)
                else:
                    cross[i,j] = (np.exp(v*T)-np.exp(-l*T))/(l+v)
        self.value += .5*np.sum((self.signal.T@cross)*self.g.T)
        self.value = float(self.value)
        assert self.value > -1e-12

    def basis(self, x):
        t = np.asarray(x)[..., None]
        return np.exp(-np.maximum(self.beta,0)*t+np.minimum(self.beta,0)*(self.T-t))

    def slope(self, x):
        return self.basis(x)@self.g

    def path(self, x):
        t = np.asarray(x)[...,None]
        A = np.broadcast_to(t, t.shape[:-1]+(len(self.beta),)).copy()
        mask = self.beta != 0
        A[...,mask] = (self.f0[mask]-self.basis(x)[...,mask])/self.beta[mask]
        return self.atoms[0]+A@self.g

    def grid(self, times):
        t = np.asarray(times)
        K = -np.diff(np.exp(-np.outer(self.rate,t)), axis=1).T@self.signal
        H = np.diff(np.diff(C(t[:,None]-t,self.rate,self.mass), axis=0), axis=1)
        L = solve(H, K, assume_a="pos")
        return float(np.sum(L*K)/2), L

    def max_error(self):
        """Independent check by quadrature away from the derivative discontinuity."""
        from scipy.integrate import quad_vec
        errors = []
        for t in np.linspace(0., self.T, 17):
            val = C([t, self.T-t],self.rate,self.mass)@self.atoms
            for x,y in ((0.,t),(t,self.T)):
                val += quad_vec(lambda u: self.slope(u)*C(t-u,self.rate,self.mass),x,y,
                                epsabs=1e-12,epsrel=1e-12)[0]
            pred = np.exp(-t*self.rate)@self.signal+self.constant
            errors.append(np.max(abs(val-pred)))
        errors.append(np.max(abs(self.path(self.T)+self.atoms[1])))
        return max(errors)
