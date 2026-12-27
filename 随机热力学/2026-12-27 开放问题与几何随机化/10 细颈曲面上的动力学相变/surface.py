"""Independent two-dimensional Q1 Galerkin check on a genus-two hyperbolic double.

CPU only. No external mesh generator. Tested with Python 3, numpy 2.1.3, scipy 1.15.3.
Examples:
  python surface.py --quick
  python surface.py --out spectrum.csv
The transition functions define a flat connection. The two waist/crossing
holonomies are supplied as log weights, real or purely imaginary.
"""
from __future__ import annotations
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
os.environ['CUDA_VISIBLE_DEVICES']='-1'
import argparse
import csv
import time
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import LinearOperator, eigs, splu
from scipy.integrate import quad

def scaffold(ell, b=1.1):
    """Half of a right-angled hexagon in Fermi coordinates.
    Cuffs of the pants have lengths ell, 2*b, 2*b.
    The half-hexagon is 0<=t=(ell/4)y<=ell/4, 0<=r<=roof(y).
    """
    a=ell/4
    T=np.tanh(a)
    B=np.tanh(b)
    H=1-(B*T)**2
    K=(1-T*T)/H
    ystar=np.arctanh((1-B*B)*T/H)/a
    w=np.arcsinh(1/np.sinh(ell/2))
    def roof(y):
        y=np.asarray(y)
        far=(y<=ystar)
        z0=(1-B*B)*T*T/H - K*np.sinh(a*y)**2
        z1=(B*T)**2-H*np.sinh(a*(1-y))**2
        z=np.where(far,z0,z1)  # sech(r)^2 without cancellation
        r=np.arccosh(1/np.sqrt(z))
        dr=a*np.where(far,np.sqrt(K)*np.sinh(a*y),-np.sqrt(H)*np.sinh(a*(1-y)))/z
        return r,dr
    return a,w,ystar,roof

def geometry_check(ell,b=1.1):
    a,w,cut,roof=scaffold(ell,b)
    def arc(y):
        r,dr=roof(y)
        return np.hypot(a*np.cosh(r),dr)
    area=8*quad(lambda y: a*np.sinh(roof(y)[0]),0,1,points=[cut],epsabs=1e-12)[0]
    leg=quad(arc,cut,1,epsabs=1e-12)[0]
    x=roof(cut)[0]; cm=a*np.cosh(x)
    slope_left=roof(cut*(1-1e-12))[1]
    slope_right=roof(cut*(1+1e-12))[1]
    angle_err=abs(1+slope_left*slope_right/cm**2)
    assert abs(area-4*np.pi)<1e-9 and abs(leg-b)<1e-9 and angle_err<1e-8
    return area,leg,angle_err

def cell_blocks(ell,n,b=1.1,sharp=False):
    """Return four-node energy and mass matrices, with exact geometric map.
    n is the number of elements per unit of inner radial distance.
    """
    a,w,cut,roof=scaffold(ell,b)
    nr=int(np.ceil(n*w))
    no=max(n+2,4)
    nl=max(2,int(np.round(n*cut)))
    nh=max(2,n-nl)
    ny=nl+nh
    ygrid=np.r_[np.linspace(0,cut,nl+1)[:-1],np.linspace(cut,1,nh+1)]
    rr,yy=np.meshgrid(np.arange(nr+no),np.arange(ny),indexing='ij')
    rr=rr.ravel(); yy=yy.ravel()
    dy=ygrid[yy+1]-ygrid[yy]
    inside=rr<nr
    mass=np.zeros((len(rr),4,4)); stiff=np.zeros_like(mass)
    pts,wts=np.polynomial.legendre.leggauss(3)
    for u,wu in zip((pts+1)/2,wts/2):
        for v,wv in zip((pts+1)/2,wts/2):
            q=(rr+u-nr)/no
            y=ygrid[yy]+v*dy
            rmax,rprime=roof(y)
            r=np.where(inside,w*(rr+u)/nr,w+q*(rmax-w))
            ru=np.where(inside,w/nr,(rmax-w)/no)
            rv=np.where(inside,0,q*rprime*dy)
            hv=a*np.cosh(r)*dy
            jac=ru*hv
            assert np.min(jac)>0
            bf=np.array([(1-u)*(1-v),u*(1-v),u*v,(1-u)*v])
            bu=np.array([-(1-v),1-v,v,-v])
            bv=np.array([-(1-u),-u,u,1-u])
            mass+=np.einsum('i,j,k->ijk',wu*wv*jac,bf,bf)
            for aa,bb,cf in [(bu,bu,(hv**2+rv**2)/jac),(bu,bv,-rv/hv),
                             (bv,bu,-rv/hv),(bv,bv,ru/hv)]:
                stiff+=np.einsum('i,j,k->ijk',wu*wv*cf,aa,bb)
    row,col=np.meshgrid(np.arange(nr+no+1),np.arange(ny+1),indexing='ij')
    vq=np.maximum(0,(row-nr)/no)
    y=ygrid[col]
    labels=[]; ac=[]; bc=[]; groups={}
    # Each group gives all nodes identified by the reflection gluings.
    for p in range(2):
        for f in range(2):
            for s in (-1,1):
                A=(1-2*f)*((1-vq)*(1+s*y)/4
                      +vq*(s==1)*np.maximum(0,(y-cut)/(1-cut))/2)
                transition=np.maximum(0,1-row*w/nr) if sharp else np.maximum(0,1-row/nr)
                B=(2*p-1)*(3*transition**2-2*transition**3 if sharp else transition)/2
                lab=np.empty_like(row)
                for i,j in np.ndindex(row.shape):
                    pp=0 if i==0 or (i==nr+no and j>=nl) else p
                    ff=0 if j==ny or (i==nr+no and j<=nl) else f
                    ss=0 if j==0 else s
                    key=(i,j,pp,ff,ss)
                    lab[i,j]=groups.setdefault(key,len(groups))
                def nodes(x):
                    return np.stack((x[rr,yy],x[rr+1,yy],x[rr+1,yy+1],x[rr,yy+1]),axis=-1)
                labels.append(nodes(lab)); ac.append(nodes(A)); bc.append(nodes(B))
    return (np.concatenate(labels),np.concatenate(ac),np.concatenate(bc),
            np.tile(stiff,(8,1,1)),np.tile(mass,(8,1,1)),w)

class Surface:
    def __init__(self,ell,n,b=1.1,sharp=False):
        self.ell=ell;self.n=n
        self.area_exact,self.leg,self.angle_err=geometry_check(ell,b)
        lab,aa,bb,k,m,self.w=cell_blocks(ell,n,b,sharp)
        self.size=int(lab.max()+1)
        self.rows=np.repeat(lab,4,axis=1).ravel()
        self.cols=np.tile(lab,(1,4)).ravel()
        # Euler characteristic of the quadrangulated quotient and flat cocycles.
        oriented=np.stack((lab,np.roll(lab,-1,axis=1)),axis=-1).reshape(-1,2)
        key=np.sort(oriented,axis=1)
        edges,count=np.unique(key,axis=0,return_counts=True)
        assert count.min()==count.max()==2
        assert self.size-len(edges)+len(lab)==-2
        for x in aa,bb:
            phase=np.full(self.size,np.nan)
            phase[lab.ravel()]=x.ravel()
            dif=x-phase[lab]
            assert np.max(abs(dif-np.round(dif)))<1e-12
            along=np.roll(x,-1,axis=1)-x
            signed=along.ravel()*np.sign(oriented[:,1]-oriented[:,0])
            order=np.lexsort((key[:,0],key[:,1]))
            assert np.max(abs(np.diff(signed[order].reshape(-1,2),axis=1)))<1e-12
        self.da=(aa[:,None,:]-aa[:,:,None]).ravel()
        self.db=(bb[:,None,:]-bb[:,:,None]).ravel()
        self.k=k.ravel()/2
        self.m=m.ravel()
        self.area_error=abs(m.sum()-4*np.pi)
    def matrices(self,u,v):
        w=np.exp(u*self.da+v*self.db)
        def put(data):
            return coo_matrix((w*data,(self.rows,self.cols)),shape=(self.size,self.size)).tocsc()
        return put(self.k),put(self.m)
    def pressure(self,u,v,shift=None):
        K,M=self.matrices(u,v)
        if shift is None:
            shift=max(0.05,0.5*((abs(u)/self.ell)**2+(abs(v)/(2*self.w))**2)+0.02)
        lu=splu(K+shift*M)
        op=LinearOperator(K.shape,matvec=lambda x:lu.solve(M@x),dtype=K.dtype)
        v0=np.random.default_rng(1121).normal(size=self.size)
        # Eigenvalues of the shifted inverse, no definiteness assumption on twisted M.
        val,z=eigs(op,k=2,which='LM',v0=v0,tol=5e-11,maxiter=4000)
        lam=shift-1/val
        j=np.argmax(lam.real)
        x=z[:,j]; h=lam[j]
        res=np.linalg.norm(K@x+h*(M@x))/(np.linalg.norm(M@x)*(1+abs(h)))
        return float(h.real),float(h.imag),float(res),float(lam[1-j].real)

def constants(kind,a,b,A=4*np.pi):
    if kind=='macro':
        return max(0,(a*a-abs(a))/2,b*b/2-1/8)
    if kind=='real':
        return (a*(np.cosh(b)-np.cos(np.pi*a))/(A*np.sin(np.pi*a)) if a
                else (np.cosh(b)-1)/(np.pi*A))
    if kind=='unitary':
        return (a*(np.cos(b)-np.cosh(np.pi*a))/(A*np.sinh(np.pi*a)) if a
                else (np.cos(b)-1)/(np.pi*A))
    raise ValueError(kind)
def run_one(ell,n,probes):
    mesh=Surface(ell,n)
    for kind,a,b in probes:
        v=b*(2*mesh.w if kind=='macro' else 1)
        u=a*ell
        phase=1j if kind=='unitary' else 1.
        # For purely imaginary holonomies the whole spectrum is nonpositive.
        shift=0.001 if kind=='unitary' else None
        lam,im,err,second=mesh.pressure(phase*u,phase*v,shift)
        y=lam if kind=='macro' else lam/ell
        ref=constants(kind,a,b)
        yield dict(kind=kind,a=a,b=b,ell=ell,n=n,nodes=mesh.size,
                   area_error=mesh.area_error,angle_error=mesh.angle_err,lam=lam,
                   imag=im,second_real=second,residual=err,scaled=y,target=ref,error=abs(y-ref))
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('spectrum.csv'))
    args=ap.parse_args()
    probes=[('real',.55,1.2),('unitary',.85,1.2),('real',0,1.2),('real',.55,0),
            ('macro',1.45,0),('macro',0,.95),('macro',.35,.2)]
    ns=[3,5] if args.quick else [3,5,8,12]
    ells=[.15,.02] if args.quick else [.3,.1,.03,.01,.003,.001]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                for row in run_one(ell,n,probes):
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                    print(f"t={time.perf_counter()-start:6.1f}s ell={ell:g} n={n} N={row['nodes']} "
                          f"{row['kind']}({row['a']},{row['b']}) {row['scaled']:.7g} "
                          f"vs {row['target']:.7g} res={row['residual']:.1e}",flush=True)
if __name__=='__main__':
    main()
