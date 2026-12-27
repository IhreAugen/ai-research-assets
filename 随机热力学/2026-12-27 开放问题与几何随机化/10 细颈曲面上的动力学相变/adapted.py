"""A conforming collar-adapted second discretization for very small ell.

The Q1 code in surface.py has large condition numbers if the collar width
shrinks too far. This independent assembly retains every angular FE mode but
separates the constant mode and represents the critical sine exactly.
The mass matrix uses the actual hyperbolic volume. No asymptotic boundary law
or two-state rate is inserted. CPU only. See the manuscript numerical section.
"""
from surface import scaffold,geometry_check,np,splu,coo_matrix,LinearOperator,eigs
from scipy.sparse import csr_matrix,diags,kron,bmat
from scipy.linalg import null_space
import scipy.linalg as la
from math import factorial
import csv, argparse, time
from pathlib import Path

def matrix(rows,cols,vals,n):
    A=coo_matrix((vals,(rows,cols)),shape=(n,n)).tocsc()
    A.eliminate_zeros()
    return A

class Adapted:
    def __init__(self,ell,n,b=1.1,frequency=1.):
        self.frequency=frequency
        if not 0<frequency<=1: raise ValueError("positive interpolation frequency <=1 required")
        geometry_check(ell,b)
        aa,w,cut,roof=scaffold(ell,b)
        nr=int(np.ceil(n*w))
        no=n+2
        nl=max(2,int(np.round(n*cut)))
        nh=max(2,n-nl); ny=nl+nh
        yg=np.r_[np.linspace(0,cut,nl+1)[:-1],np.linspace(cut,1,nh+1)]
        nt=4*ny
        self.ell=ell;self.n=n;self.nr=nr;self.nt=nt
        self.w=w
        # Ring 0 is common. Each half has nr rings, including the outer interface.
        first=(2*nr+1)*nt
        def ring(p,i):
            return ((p*nr+i) if i else 0)*nt
        def angle(f,s,j):
            if f==0:
                return ny+s*j
            return (3*ny-s*j)%nt
        memo={}
        core=[]
        def idx(p,f,s,i,j):
            if i==0:
                return ring(p,nr)+angle(f,s,j)
            pp=0 if i==no and j>=nl else p
            ff=0 if j==ny or (i==no and j<=nl) else f
            ss=0 if j==0 else s
            return memo.setdefault((pp,ff,ss,i,j),first+len(memo))
        # For the constrained outer nodes the angular gauge A is bilinear.
        for p in range(2):
            for f in range(2):
                for s in (-1,1):
                    for i in range(no):
                        for j in range(ny):
                            labels=[]; gauge=[]
                            for I,J in ((i,j),(i+1,j),(i+1,j+1),(i,j+1)):
                                labels.append(idx(p,f,s,I,J))
                                top=(s==1)*max(0,(yg[J]-cut)/(1-cut))/2
                                gauge.append((1-2*f)*((1-I/no)*(1+s*yg[J])/4+I/no*top))
                            core.append((labels,gauge,i,j))
        size=first+len(memo);self.size=size
        assert size-8*(nr+no)*ny==-2
        # Covariant stiffness on isotropic outer rectangles.
        lab,ag,ii,jj=map(np.asarray,zip(*core))
        dy=yg[jj+1]-yg[jj]
        mats=[np.zeros((len(core),4,4)) for _ in range(4)]
        gp,gw=np.polynomial.legendre.leggauss(4)
        for u,wu in zip((gp+1)/2,gw/2):
            for v,wv in zip((gp+1)/2,gw/2):
                b0=np.array([(1-u)*(1-v),u*(1-v),u*v,(1-u)*v])
                bu=np.array([-(1-v),1-v,v,-v])
                bv=np.array([-(1-u),-u,u,1-u])
                rtop,dr=roof(yg[jj]+dy*v)
                r=w+(rtop-w)*(ii+u)/no
                ru=(rtop-w)/no
                rv=dr*dy*(ii+u)/no
                hv=aa*np.cosh(r)*dy
                jac=ru*hv
                weight=wu*wv
                mats[0]+=np.einsum('i,j,k->ijk',jac*weight,b0,b0)
                for l,h,c in [(bu,bu,(hv**2+rv**2)/jac),(bu,bv,-rv/hv),
                              (bv,bu,-rv/hv),(bv,bv,ru/hv)]:
                    z=weight*c/2
                    al=ag@l; ah=ag@h
                    mats[1]+=np.einsum('i,j,k->ijk',z,l,h)
                    mats[2]+=np.einsum('i,j,k->ijk',z*ah,l,b0)
                    mats[2]-=np.einsum('i,j,k->ijk',z*al,b0,h)
                    mats[3]-=np.einsum('i,j,k->ijk',z*al*ah,b0,b0)
        rows=np.repeat(lab,4,axis=1).ravel();cols=np.tile(lab,(1,4)).ravel()
        # Periodic angular Q1, defined on the same nonuniform knots as the core.
        dy0=np.diff(yg)/4
        hth=np.r_[dy0[::-1],dy0,dy0[::-1],dy0]
        mass=np.zeros((nt,nt));L=mass.copy();C=mass.copy()
        for j,h in enumerate(hth):
            nodes=[j,(j+1)%nt]
            sel=np.ix_(nodes,nodes)
            mass[sel]+=h*np.array([[2,1],[1,2]])/6
            L[sel]+=np.array([[1,-1],[-1,1]])/h
            C[sel]+=np.array([[0,-1],[1,0]])
        weights=mass.sum(axis=1)
        Q=np.column_stack((np.ones(nt),null_space(weights.reshape(1,-1))))
        def transformed(op,zero):
            out=Q.T@op@Q
            out[:,0]=0;out[0,:]=0;out[0,0]=zero
            return out
        self.Am=transformed(mass,1)
        self.Al=transformed(L,0)
        self.Ac=transformed(C,0)
        # The last ring of each half also belongs to the outer core.
        trans=diags(np.ones(size),format='lil')
        for p in range(2):
            start=ring(p,nr)
            trans[start:start+nt,start:start+nt]=Q
        trans=trans.tocsc()
        self.core=[(trans.T@matrix(rows,cols,m.ravel(),size)@trans).tocsc() for m in mats]
        # The angular constant is the first coordinate in each ring basis.
        self.one=np.ones(size)
        self.one[:first]=np.tile(np.r_[1.,np.zeros(nt-1)],2*nr+1)
        # On each radial interval, interpolate by solutions of phi''+frequency^2 phi=0.
        rg=np.linspace(0,w,nr+1)
        t=2*np.arctan(np.exp(-rg))   # pi/2 - arctan(sinh r), computed stably
        h=t[:-1]-t[1:]
        self.rg=rg
        tri=np.zeros((nr,2,2))
        tri[:,0,0]=tri[:,1,1]=frequency/np.tan(frequency*h)
        tri[:,0,1]=tri[:,1,0]=-frequency/np.sin(frequency*h)
        # Volume and flat mass quadrature on sine elements.
        mx=np.zeros_like(tri);mv=np.zeros_like(tri)
        gp,gw=np.polynomial.legendre.leggauss(8)
        for z,wt in zip((gp+1)/2,gw/2):
            pos=t[:-1]-z*h
            phi=np.column_stack((np.sin(frequency*h*(1-z)),np.sin(frequency*h*z)))/np.sin(frequency*h[:,None])
            part=np.einsum('i,ij,ik->ijk',h*wt,phi,phi)
            mx+=part
            mv+=part*(ell/np.sin(pos)**2)[:,None,None]
        rnodes=np.column_stack((np.arange(nr),np.arange(1,nr+1)))
        def radial(block):
            return matrix(np.repeat(rnodes,2,axis=1).ravel(),np.tile(rnodes,(1,2)).ravel(),
                          block.ravel(),nr+1)
        self.stiff=radial(tri)
        self.flat=radial(mx)
        self.vol=radial(mv)
        self.angles=nt
        self.rings=[np.concatenate([np.arange(ring(p,i),ring(p,i)+nt)
                                   for i in range(nr+1)]) for p in range(2)]
        # Radial primitive with unit difference across the waist.
        y=np.maximum(0,1-rg)
        self.primitive=np.repeat((3*y*y-2*y*y*y)/2,nt)

    def model(self,a):
        return Weights(self,a)

class Weights:
    def __init__(self,surf,a):
        self.surface=surf
        ell=surf.ell
        # H = angular stiffness plus ell^2 frequency^2 mass. Fill the mean exactly.
        H=surf.Al/ell+a*surf.Ac+ell*(surf.frequency**2-a*a)*surf.Am
        dH=surf.Ac-2*a*ell*surf.Am
        K=(kron(ell*surf.stiff,surf.Am)+kron(surf.flat,H))/2
        Ka=kron(surf.flat,dH)/2
        M=kron(surf.vol,surf.Am)
        m,k,k1,k2=surf.core
        self.parts={}
        for key,collar,core in [('K',K,k+(a*ell)*k1+(a*ell)**2*k2),
                              ('M',M,m),('D',Ka,ell*k1+2*a*ell**2*k2)]:
            c=collar.tocoo();outer=core.tocoo()
            v=surf.primitive[c.col]-surf.primitive[c.row]
            r0,r1=surf.rings
            self.parts[key]=(np.r_[r0[c.row],r1[c.row],outer.row],
                             np.r_[r0[c.col],r1[c.col],outer.col],
                             np.r_[c.data,c.data,outer.data],
                             np.r_[-v,v,np.zeros_like(outer.data)])
    def mat(self,key,b=0,degree=0):
        rows,cols,vals,dv=self.parts[key]
        if degree:
            nz=dv!=0
            rows=rows[nz];cols=cols[nz];vals=vals[nz];dv=dv[nz]
            vals=vals*dv**degree/factorial(degree)
        if b:
            vals=vals*np.exp(b*dv)
        return matrix(rows,cols,vals,self.surface.size)

    def main_pair(self,b):
        surf=self.surface
        eps=np.sqrt(surf.ell)
        K=self.mat('K',b);M=self.mat('M',b)
        shift=1.25*eps
        lu=splu(shift*M+K)
        def solve(left):
            H=M.T if left else M
            trans='T' if left else 'N'
            op=LinearOperator(K.shape,matvec=lambda x:lu.solve(H@x,trans=trans),dtype=float)
            eig,vec=eigs(op,k=2,v0=np.random.default_rng(1118).normal(size=surf.size),
                         which='LM',tol=3e-12,maxiter=5000)
            lam=shift-1/eig
            j=lam.real.argmax()
            assert abs(lam[j].imag)<1e-8
            return lam[j].real,vec[:,j].real
        l1,right=solve(False)
        l2,left=solve(True)
        lam=(l1+l2)/2
        scale=left@(M@right)
        d=-left@(self.mat('D',b)@right)/scale
        p=-left@((self.mat('K',b,1)+lam*self.mat('M',b,1))@right)/scale/eps
        return lam/eps,d,p,abs(l1-l2)/eps

    def cumulants(self,us,order=32,shift=.17):
        surf=self.surface
        eps=np.sqrt(surf.ell)
        N=surf.size
        init=surf.one
        scale=la.norm(init)
        ks=[self.mat('K',degree=j) for j in range(5)]
        ms=[self.mat('M',degree=j) for j in range(5)]
        def lift(xs):
            return bmat([[xs[i-j] if j<=i else None for j in range(5)]
                          for i in range(5)],format='csc')
        K=lift(ks)
        M=lift(ms)
        shifted=[k+shift*m for k,m in zip(ks,ms)]
        lu=splu(shifted[0])
        def solve(rhs):
            y=rhs.reshape(5,N).copy()
            for i in range(5):
                for j in range(1,i+1):
                    y[i]-=shifted[j]@y[i-j]
                y[i]=lu.solve(y[i])
            return y.reshape(-1)
        Q=np.zeros((5*N,order),order='F')
        Q[:N,0]=init/scale
        for j in range(1,order):
            z=solve(M@Q[:,j-1])
            for _ in (0,1):
                z-=Q[:,:j]@(Q[:,:j].T@z)
            h=la.norm(z)
            if h<1e-13:
                Q=Q[:,:j]
                break
            Q[:,j]=z/h
        mQ=M@Q
        A=-la.solve(Q.T@mQ,Q.T@(K@Q))
        end=np.array([init@mQ[j*N:(j+1)*N] for j in range(5)])*scale/(4*np.pi)
        times=2*np.pi*us/eps
        Z=np.array([end@la.expm(t*A)[:,0] for t in times]).T
        norm=Z/Z[0]
        odd=max(abs(norm[[1,3]]).ravel())
        return Z[0],2*norm[2],12*(norm[4]-.5*norm[2]**2)/norm[2],odd

def measurements(mesh,quick=False):
    us=np.array([.35,.5,.75,1.,1.25,1.5,2.,2.5,3.,4.,5.,6.])
    model=mesh.model(1.)
    eps=np.sqrt(mesh.ell)
    scaled,d,p,gap=model.main_pair(1.2)
    obs=model.cumulants(us,34,max(.005,3*eps))
    ref=model.cumulants(us,28,max(.008,2.5*eps))
    for j,u in enumerate(us):
        yield dict(ell=mesh.ell,n=mesh.n,nodes=mesh.size,u=u,
                   scaled=scaled,scaled_target=np.cosh(.6)/(2*np.pi),waist=d,waist_target=.25,
                   traverse=p,traverse_target=np.sinh(.6)/(4*np.pi),dual_gap=gap,
                   z=obs[0][j],z_target=np.cosh(u),k2=obs[1][j],k2_target=u*np.tanh(u)/4,
                   ratio=obs[2][j],ratio_target=(1+6*u/np.sinh(2*u))/4,
                   krylov_change=abs(obs[2][j]-ref[2][j]),odd_max=obs[3])
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('adapted.csv'))
    args=ap.parse_args()
    ns=[3,5] if args.quick else [4,6,8]
    ells=[.01,.001,1e-5] if args.quick else [.03,.01,.003,.001,.0003,.0001,3e-5,1e-5,3e-6,1e-6]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                mesh=Adapted(ell,n)
                for row in measurements(mesh,args.quick):
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                    if row['u'] in [1.,5.]:
                        print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} u={row['u']} "
                              f"L={row['scaled']:.6f} d={row['waist']:.6f} p={row['traverse']:.6f} "
                              f"Z={row['z']:.5g} R={row['ratio']:.6g} v {row['ratio_target']:.6g} "
                              f"dk={row['krylov_change']:.1e} odd={row['odd_max']:.1e}",flush=True)
if __name__=='__main__':
    main()
