"""A second route to the boundary constants, independent of the finite chain.
Python 3, NumPy, SciPy and mpmath. CPU only.  The interval-arithmetic part
brackets kappa.  The FFT and finite-section calculations are numerical checks.
"""
import os
for _key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[_key]='4'
import numpy as np
from scipy.special import gammaln, xlogy
from mpmath import iv
from abel import coeffs
from functools import lru_cache

def kappa_enclosure(steps=12000):
    """Interval recursion; h(t) between 2/t+1/6 and 2/t+1/6+t/6."""
    iv.dps=50
    t=p=iv.mpf(1)
    prefix=iv.mpf(-1)
    for i in range(steps):
        if i:prefix+=p
        q=iv.exp(-t)
        p*=q
        t=1-q
    lower=prefix+p*(2/t+iv.mpf(1)/6)
    upper=lower+p*t/6
    return lower.a,upper.b

@lru_cache(maxsize=5)
def corrector(degree):
    return list(map(float,coeffs(degree)))

def green_at(z,steps=44,degree=12):
    """Compute G(z)=sum_n [f_n(z)-f_n(0)] by accelerating the Abel equation."""
    t,t0=1.-z,1.
    value=0.
    for i in range(steps):
        value=value+(t0-t)
        t,t0=-np.expm1(-t),-np.expm1(-t0)
    a=corrector(degree)
    poly=np.polynomial.polynomial.polyval
    return value-2*np.log(t/t0)+poly(t,a)-poly(t0,a)

def g_coeff(n,steps=44,degree=12,factor=16):
    F=1<<((factor*n-1).bit_length())
    r=np.exp(-34./F)
    z=r*np.exp(2j*np.pi*np.arange(F)/F)
    a=np.fft.fft(green_at(z,steps,degree))/F
    g=a[:n+1].real/r**np.arange(n+1)
    assert np.max(abs(a.imag))<1.e-11 and np.min(g[1:])>0
    g[0]=0.
    return g

def g_tests(n=256):
    g=g_coeff(n)
    h=g_coeff(n,86,15,32)
    assert max(abs(g-h))<5.e-13
    i=np.arange(n+1)
    p=g*np.exp(-i)
    k=(i-1)@p
    assert abs(p.sum()-1.)<1.e-12
    print('G(0), G(exp(-1)), kappa, max abs diff between FFT runs')
    print(g[0],p.sum(),k,np.max(abs(g-h)))
    print('i, g_i, g_i exp(-i), (i-1)g_i exp(-i), slope after i-1')
    for j in range(1,13):
        print(j,*['%.12g'%x for x in (g[j],p[j],(j-1)*p[j],p[j+1:].sum())])
    return k

def poisson_kernel(n):
    i=np.arange(n+1,dtype=float)
    B=xlogy(i[None,:],i[:,None])-i[:,None]-gammaln(i+1)[None,:]
    return np.exp(B)

def blocks(n=1024,ms=(2,3,4,6,8,12,16),pad=1.8):
    """Finite nonnegative sub-sums, up to intermediate-state truncation errors.
    Report a convergence diagnostic, NOT upper/lower enclosures for D_m.
    """
    end=int(np.ceil(pad*n))
    K=poisson_kernel(end)
    H=K[:n+1].copy()
    g=g_coeff(n)
    row=np.zeros(end+1)
    row[1]=1.
    q=np.exp(-1.)
    for m in range(2,max(ms)+1):
        q=np.exp(q-1.)
        row+=H[1]
        H=H@K
        if m not in ms:continue
        d=g[:,None]*H[:,:n+1]
        d[0]=row[:n+1]
        d[0,0]=0.
        i=np.arange(1,n+1)
        d[1:,0]=g[1:]*q**i
        ok=(d>0.)&(d.T>0.)
        ok[1:,0]=ok[0,1:]=(d[0,1:]>0.)|(m==2)
        assert d[~ok].sum()<1.e-48
        L=np.log(np.where(ok&(d>0.),d,1.))
        L[1:,0]=np.where(ok[1:,0],np.log(g[1:])+i*np.log(q),0.)
        if m==2:
            L[0,1:]=-1.-gammaln(i+1.)
            L[0,1]=np.log1p(np.exp(-1.))
        j=(d-d.T)*(L-L.T)
        assert j.min()>=-1.e-17
        missing=max(abs(1.-H.sum(axis=1)))
        for k in (n//8,n//4,n//2,n):
            yield (m,k,j[:k+1,:k+1].sum()*.5,j[0,1:k+1].sum(),missing)
if __name__=='__main__':
    low,high=kappa_enclosure()
    print('kappa enclosed by',low,high)
    k=g_tests()
    assert float(low)<k<float(high)
    print('steps, cut, D_m section, edges touching zero, max killed mass')
    for x in blocks():
        print(*x[:2],*('%.12g'%z for z in x[2:]))
