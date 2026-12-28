"""Finite-parameter affinity envelope. CPU-only deterministic check.

Reference scalar root, two-moment optimization and explicit smooth torus
approximants with a Fourier-calibrated long-time entropy variance.
"""
import os
for k in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[k]='1'
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
from pathlib import Path
import csv
import numpy as np
from scipy.optimize import brentq
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply
from scipy.special import ndtr
BASE=Path(__file__).resolve().parent
def bound(M,a):
    def val(x):return x*np.exp(-a/x) if x>0 else 0.
    def der(x):return (1+a/x)*np.exp(-a/x) if x>0 else 0.
    def hi(l):return (M-l)/(1-l)
    def gap(l):
        h=hi(l)
        return der(l)+der(h)-2*(val(h)-val(l))/(h-l)
    l=brentq(gap,0,1-1.e-10,xtol=1.e-14) if a>M else 0.
    h=hi(l)
    return l,h,((h-1)*val(l)+(1-l)*val(h))/(h-l)

def check_dual():
    gaps=[]
    for M in (1.1,1.5,2.,4.,8.):
        for a in np.geomspace(.1,30,35):
            lo,hi,opt=bound(M,a)
            ls=np.linspace(.000001,.999999,5000)
            hs=(M-ls)/(1-ls)
            scan=((hs-1)*ls*np.exp(-a/ls)+(1-ls)*hs*np.exp(-a/hs))/(hs-ls)
            gaps.append(opt-scan.max())
            if lo>0:
                der=lambda x:(1+a/x)*np.exp(-a/x)
                quadcoef=(der(hi)-der(lo))/(2*(hi-lo))
                x=np.geomspace(.00001,max(50,hi+1),1000)
                b=lo*np.exp(-a/lo)+der(lo)*(x-lo)+quadcoef*(x-lo)**2
                assert np.min(b-x*np.exp(-a/x))>-1.e-10
    assert min(gaps)>-2.e-10
    print('Two-point grids checked',len(gaps),'worst excess',max(-min(gaps),0.))

def profile(M,a,j):
    """Smooth a positive periodic two-level density with the heat kernel."""
    sigma=4.
    target,_,H=bound(M,a)
    extra=.25/j
    l=target+(1-target)*extra/20
    mu=M+extra
    h=(mu-l)/(1-l)
    w=(1-l)/(h-l)
    sm=extra/(5*(h-l)**2)
    # Fixed smooth profile, with exact W up to a Gaussian Fourier tail.
    L=100./sm
    n=np.arange(1,int(np.ceil(1.6/sm))+1)
    coeff=(h-l)*np.sin(np.pi*w*n)/(np.pi*n)*np.exp(-2*np.pi**2*sm**2*n**2)
    W=2*np.sum(coeff**2/(sigma+.5*(2*np.pi*n/L)**2))
    amp=np.sqrt((M-1)/(sigma*W))
    assert 0<amp<1
    def density(x):
        # Sum neighboring Gaussian images. Omitted images have probability
        # below double precision for these parameters.
        prob=np.zeros_like(x)
        for m in (-1,0,1):
            prob+=ndtr((x+w/2+m)/sm)-ndtr((x-w/2+m)/sm)
        return 1+amp*(l-1+(h-l)*prob)
    def evaln(N):
        x=(np.arange(N)+.5)/N-.5
        r=density(x)
        assert abs(r.mean()-1)<3.e-12 and min(r)>0
        beta=0.5*(N/L)**2
        # Generator of the Hellinger semigroup on the unit period.
        row=beta/r
        A=diags([row[1:],-(2*beta+sigma/4)/r,row[:-1],row[:1],row[-1:]],
                 [-1,0,1,N-1,1-N],shape=(N,N),format='csr')
        T=4*a/sigma
        # Compare rough and refined uniform grids.
        val=r@expm_multiply(T*A,np.ones_like(r))/N
        return val,np.mean(r*np.exp(-a/r))
    N=int(np.ceil(3/sm))
    v0,_=evaln(N)
    v,frozen=evaln(2*N)
    assert v<H+1.e-6
    return dict(M=M,a=a,j=j,lower=l,upper=h,smoothing=sm,torus_length=L,
                amplitude=amp,V=2*sigma*(1+sigma*W*amp**2),target=H,
                affinity=v,frozen=frozen,grid_shift=abs(v-v0))

if __name__=="__main__":
    check_dual()
    data=[]
    for a in (1.,2.,4.,6.):
        for j in (1,2,4):
            row=profile(2.,a,j)
            data.append(row)
        print('M=2',a, 'optimal',format(row['target'],'.8g'),
              'approximants',*(format(r['affinity'],'.8g') for r in data[-3:]))
    with open(BASE/'finite_bounds.csv','w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(data[0]))
        w.writeheader();w.writerows(data)
    print('maximum grid shift',max(r['grid_shift'] for r in data))
