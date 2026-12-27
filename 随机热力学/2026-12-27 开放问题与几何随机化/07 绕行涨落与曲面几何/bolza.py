"""Fourth cumulants on the genus-two surface y^2=z(z^4-1).
The deck-even sector is solved on S^2 by a real spherical harmonic Galerkin
method. Quadrature variables resolve all six branch-point singularities.
Uses NumPy, SciPy. CPU only. See the manuscript for normalization.
"""
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='4'
import numpy as np
from scipy.linalg import eigh
from scipy.special import roots_legendre
from pathlib import Path
from math import pi,sqrt
import csv
HERE=Path(__file__).resolve().parent

def quadrature(nq):
    # 48 octahedral sectors n=normalize(permutation of (1,s,st)) with signs.
    # Only 3 are needed for functions invariant under horizontal D4 and z-reflection.
    x,w=roots_legendre(nq)
    x=(x+1.)*.5
    s,t=(v.ravel() for v in np.meshgrid(x,x))
    v=np.outer(w,w).ravel()*.25
    u=np.sqrt(1+s*s*(1+t*t))
    density=1/np.sqrt((1+s*s)*(1+t*t)*(1+s*s*t*t))
    beta=v*density
    Z=48*sum(beta)
    r0=np.ones_like(s)
    px=np.r_[s,r0,r0]/np.tile(u,3)
    py=np.r_[s*t,s*t,s]/np.tile(u,3)
    pz=np.r_[r0,s,s*t]/np.tile(u,3)
    prob=np.tile(beta,3)*(16/Z)
    invdensity=Z*np.tile(s/(density*u**3),3)
    h=4*pi-invdensity
    assert abs(prob.sum()-1)<2.e-12 and abs(prob@h)<2.e-10
    assert abs(prob@(pz*pz)-1/3)<2.e-11
    return px,py,pz,prob,invdensity,Z

def normalized_modes(px,py,pz,lmax,parity):
    """Orthonormal real cos(m phi) harmonics with m=0,4,... and fixed parity."""
    modes=[(l,m) for m in range(0,lmax+1,4) for l in range(m+parity,lmax+1,2)]
    plane=px+1j*py
    diag=np.full(len(px),1/sqrt(4*pi),dtype=complex)
    for m in range(lmax+1):
        if m>0:diag*=-sqrt((2*m+1)/(2*m))*plane
        if m%4:continue
        a=diag.real*(1 if m==0 else sqrt(2))
        b=None
        if parity==0:yield (m,m),a
        for l in range(m+1,lmax+1):
            v=sqrt((4*l*l-1)/(l*l-m*m))*pz*a
            if b is not None:
                v-=sqrt((2*l+1)*((l-1)**2-m*m)/((2*l-3)*(l*l-m*m)))*b
            b,a=a,v
            if l%2==parity:yield (l,m),v

def build(lmax,nq,parity,check=False):
    px,py,pz,w,iw,Z=quadrature(nq)
    n=sum((lmax-m-parity)//2+1 for m in range(0,lmax+1,4))
    Y=np.empty((n,len(w)))
    deg=np.empty(n)
    j=-1
    for j,((l,m),a) in enumerate(normalized_modes(px,py,pz,lmax,parity)):
        Y[j]=a
        deg[j]=l
    assert j+1==n
    if check:
        norm=(Y*(iw*w))@Y.T
        assert np.max(abs(norm-np.eye(n)))<2.e-10
    M=(Y*w)@Y.T
    Y*=w
    B=Y@(pz if parity else (iw-4*pi))
    return (deg, (M+M.T)*.5, B)

def spectral(system,shift,lcut,parity):
    # r=1+shift*(4pi-1/w) so r w=(1+4pi*shift)*w-shift.
    deg0,M0,b0=system
    use=np.where(deg0<=lcut)[0]
    deg=deg0[use]
    b=b0[use]*(1. if parity else shift)
    mass=(1+4*pi*shift)*M0[np.ix_(use,use)]-shift*np.eye(len(use))
    rate=deg*(deg+1)
    k,v=eigh(np.diag(rate),mass,driver='gvd')
    if not parity:
        assert abs(k[0])<2.e-8 and abs(b@v[:,0])<1.e-10
        k,v=k[1:],v[:,1:]
    assert min(k)>0
    return k,(b@v)**2

def filterval(x):
    # 6(x-1+exp(-x))/x^2, regular at zero.
    x=np.asarray(x)
    small=abs(x)<.005
    q=np.empty_like(x)
    u=x[small]
    q[small]=3.-u*(1.-u*(.25-u*(.05-u*(1./120-u/840.))))
    a=x[~small]
    q[~small]=6*(a+np.expm1(-a))/a**2
    return q

def normalized(systems,shift,lcut,ts):
    val=np.zeros(len(ts))
    for parity,system in enumerate(systems):
        if not parity and shift==0:continue
        k,w=spectral(system,shift,lcut,parity)
        val+=filterval(np.outer(ts,k))@w
    return val

def kz_values(lmax=96,nq=124):
    # Long-time value needs only projections of the source, since
    # stiffness is diagonal. Canonical KZ = 12*pi sum |B|^2/(l(l+1)).
    px,py,pz,w,iw,Z=quadrature(nq)
    shells=np.zeros(lmax+1)
    for (l,m),v in normalized_modes(px,py,pz,lmax,1):
        b=(w*pz)@v
        shells[l]+=12*pi*b*b/(l*(l+1))
    return np.cumsum(shells),Z,w@((iw-4*pi)**2)

def convergence(lmax=64,nq=84,cuts=(16,24,32,48,64)):
    systems=[build(lmax,nq,k,check=(lmax<=72)) for k in (0,1)]
    w=quadrature(nq)[3]
    v=quadrature(nq)[4]
    print('minimum r for the largest shift',1+.04*(4*pi-max(v)))
    times=np.array([.003,.01,.03,.06,.09,.12,.18,.24])
    pred=w@((v-4*pi)**2)/9
    print('limit: normalized gain / T^2',pred,flush=True)
    rows=[]
    for lcut in cuts:
        base=normalized(systems,0.,lcut,times)
        tilted=np.array([normalized(systems,t/6,lcut,[t])[0] for t in times])
        for t,b,d in zip(times,base,tilted):
            rows.append([lcut,t,b,d,1/(1+4*pi*t),(b-d)/t**2])
        print('L',lcut,'first and fourth checks',rows[-len(times)],rows[3-len(times)],flush=True)
    return rows,systems
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--quick',action='store_true')
    args=parser.parse_args()
    n=60 if args.quick else 148
    shells,Z,var=kz_values(n,n+30)
    print('Z',Z,'curvature variance',var,flush=True)
    for k in (12,24,40,60,72,88,104,124,148):
        if k<=n: print('KZ partial sum',k,shells[k],flush=True)
    rows,systems=convergence(40,54,(12,24,32,40)) if args.quick else convergence()
    if not args.quick:
        with (HERE/'bolza_finite.csv').open('w',encoding='utf-8',newline='') as fh:
            u=csv.writer(fh);u.writerow(['cut','T','canonical_excess','retimed_excess','bound','gain_over_Tsq']);u.writerows(rows)
        with (HERE/'bolza_kz.csv').open('w',encoding='utf-8',newline='') as fh:
            u=csv.writer(fh);u.writerow(['L','KZ_partial']);u.writerows(enumerate(shells))
        np.savez(HERE/'bolza_spectrum.npz',degree0=systems[0][0],degree1=systems[1][0],mass0=systems[0][1],mass1=systems[1][1],b0=systems[0][2],b1=systems[1][2])
