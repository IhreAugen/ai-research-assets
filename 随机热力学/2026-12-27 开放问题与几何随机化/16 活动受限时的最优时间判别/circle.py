"""The long-movie variational problem on a circle. Floating-point upper/lower checks."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key] = '1'
import numpy as np
from scipy.linalg import solve

def penalty(v,u):
    S, C = np.sinh(v), np.cosh(v)
    D = S*C+v
    U = np.asarray(u,dtype=float)
    # r cosh(r) - sinh(r) with series for small r
    A = U*np.cosh(U) - np.sinh(U)
    p = (U**2)*U
    A = np.where(U<.04,p*(1/3+U**2*(1/30+U**2*(1/840+U**2/45360))), A)
    a = -2*np.sinh(U/2)**2 + S*C/D*U*np.sinh(U)-S*S/D*A
    b = 1-((S+v*C)*np.cosh(v-U)-S*(v-U)*np.sinh(v-U))/D
    return np.where(U<.3,a,b)


def lattice(v,N):
    # Normalized, folded Cauchy weights at 2*pi*k/v, aggregated by residue class.
    z = v/2/np.tanh(v/2)
    g = .5*v/N*np.sinh(v/N)/(2*np.sinh(.5*v/N)**2+2*np.sin(np.pi*np.arange(N)/N)**2)
    assert abs(g.sum()/z-1)<1e-12
    return g/z


def solve_ring(v,N,verbose=False,start=None,tol=1e-12):
    M = N//2
    u = np.arange(M+1)*v/N
    c = penalty(v,u)
    g = lattice(v,N)
    def eval_at(y,full=False):
        a = np.zeros(N)
        a[1:M+1] = y
        psi = np.fft.fft(a).real-a.sum()
        p = g*np.exp(psi)
        val = np.log(p.sum())+c[1:]@y
        p /= p.sum()
        Y = np.fft.fft(p).real
        grad = Y[1:M+1]-1+c[1:]
        if full:
            return val,grad,Y,p
        return val,grad
    if start is None:
        y = 2*np.exp(-u[1:])/np.arange(1,M+1)
        y[u[1:]>.36*v]=0
    else:
        y = start
    # Bound-constrained Newton on the nonzero Levy weights
    for n in range(90):
        val,d,Y,p = eval_at(y,True)
        active=np.where(y>0)[0]
        gap=max(-min(d),max(abs(d[active])))
        if verbose: print(n,np.exp(val),len(active),gap,y@d)
        if gap<tol: break
        pick=(d<-.4*tol)&(d<=np.r_[np.inf,d[:-1]])&(d<=np.r_[d[1:],np.inf])
        S = np.union1d(active,np.flatnonzero(pick))
        H = (.5*(Y[np.add.outer(S+1,S+1)%N]+Y[np.subtract.outer(S,S)%N])
             -np.outer(Y[S+1],Y[S+1]))
        rhs = H@y[S]-d[S]
        I = np.arange(len(S))
        while True:
            z = solve(H[np.ix_(I,I)],rhs[I],assume_a='pos',check_finite=False)
            if min(z)>=0: break
            I=I[z>0]
        w = np.zeros(M)
        w[S[I]]=z
        b = (w-y)@d
        for j in range(28):
            yy = (1-2.**(-j))*y+2.**(-j)*w
            if eval_at(yy)[0] < val+0.01*2.**(-j)*b+8e-15:
                y = yy
                break
        else: raise ArithmeticError('line search')
    else: raise ArithmeticError('solver')
    return np.exp(val),u[1:],c[1:],y,d,Y,p


def bounds(v, N=512, M=65536):
    """Upper bound from a lattice Levy measure, lower from a dual probability.

    The interpolation error is analytic. As for activity.py the floating point
    implementation of the test does not enclose rounding errors.
    """
    assert N % 2 == 0 and M % 2 == 0 and N < M
    up,u,c,y,d,Y,p = solve_ring(v,N,tol=2e-12)
    J = N//2
    n = np.arange(J+1)
    q = 2*np.pi*n/v
    P = 1/(1+q*q)/(v/2/np.tanh(v/2))
    # Retain finitely many frequencies of the primal tilted distribution.
    a = P*p[:J+1]/lattice(v,N)[:J+1]
    a[1:] *= 2
    a[0] = 1-a[1:].sum()
    assert min(a)>0
    z = np.arange(M//2+1)*(v/M)
    C = np.empty_like(z)
    S,Cv = np.sinh(v),np.cosh(v)
    C[0] = .5*(S*Cv-v)/(S*Cv+v)
    C[1:] = penalty(v,z[1:])/(z[1:]**2)
    assert min(C)>0
    A = np.zeros(M)
    A[:len(a)] = a
    H = 1-np.fft.rfft(A).real
    H[1:] /= z[1:]**2
    # Direct summation near zero avoids cancellation of 1 minus a cosine.
    H[:30] = .5*(np.sinc(np.outer(z[:30],q)/(2*np.pi))**2)@(a*q*q)
    slack = (v/M)**2*(4+a@q**4)/96
    scale = min(1.,min((C-slack)/H))
    assert .95 < scale <= 1.
    a[1:] *= scale
    a[0] = 1-a[1:].sum()
    P[1:] *= 2
    low = np.exp(-a@np.log(a/P))
    assert max(2/np.e,low)-1e-11 <= up < 1
    return dict(v=v, m=2*v*np.tanh(v), upper=up, lower=low, N=N, M=M,
                cost=c@y, scale=scale, chord_bound=slack, support_end=u[y>0][-1])


if __name__ == '__main__':
    for v in (.5,1.,2.,4.,8.,12.,16.):
        print(bounds(v))
