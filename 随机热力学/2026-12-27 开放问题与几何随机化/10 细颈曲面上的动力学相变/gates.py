"""Endpoint and detector tests in the critical stationary driven diffusion.

The same hyperbolic double and a fresh left/right eigensolve are used for
each geometry. Physical endpoint insertions are nodal interpolants. No
matrix element of the analytic two-state reduction is used by the solver.
Running with --quick makes a small, separate table when --out is supplied.
"""
from adapted import Adapted,np,csv,Path,time,argparse,bmat,la,splu,LinearOperator,eigs
from scipy.integrate import quad

def shape(z):
    z=np.clip(z,0.,1.)
    return z*z*(3.-2.*z)

def local_moment(j):
    # x = arctan(sinh(r)) + pi/2, dx = sech(r) dr at the waist.
    part=quad(lambda r: (0.5*shape(r))**j/np.cosh(r),0.,1.,
              epsabs=1e-14,epsrel=1e-14)[0]
    tail=0.5**j*(2*np.arctan(np.exp(-1.)))
    return 2*(part+tail)/np.pi

def spectral(model):
    eps=np.sqrt(model.surface.ell)
    K=model.mat('K')
    M=model.mat('M')
    N=M.shape[0]
    # One inverse with independent left/right Arnoldi iterations.
    shift=eps*.43
    lu=splu(shift*M+K)
    def solve(left):
        H=M.T if left else M
        trans='T' if left else 'N'
        op=LinearOperator(M.shape,matvec=lambda x:lu.solve(H@x,trans=trans),dtype=float)
        eig,vec=eigs(op,k=4,v0=np.random.default_rng(952+int(left)).normal(size=N),
                     which='LM',tol=3e-12,maxiter=5000)
        lam=shift-1/eig
        js=lam.real.argsort()[::-1]
        assert np.max(abs(lam[js[:2]].imag))<1e-8
        return lam[js[:2]].real,vec[:,js[0]].real
    lr,r=solve(False)
    ll,l=solve(True)
    vals=(lr+ll)/2
    # The normalization of each eigenfunction may be chosen freely.
    # Fix both signs by their overlaps with the interpolated constant.
    r*=np.sign(model.surface.one@(M@r))
    l*=np.sign(l@(M@model.surface.one))
    s=l@(M@r)
    assert s>0
    r/=np.sqrt(s)
    l/=np.sqrt(s)
    return vals[0],(vals[0]-vals[1])/eps,np.max(abs(lr-ll))/eps,r,l

def projected(model,us,lam,r,l,order,shift):
    eps=np.sqrt(model.surface.ell)
    N=model.surface.size
    scale=la.norm(r)
    ks=[model.mat('K',degree=j) for j in range(5)]
    ms=[model.mat('M',degree=j) for j in range(5)]
    def lift(xs):
        return bmat([[xs[i-j] if j<=i else None for j in range(5)]
                     for i in range(5)],format='csc')
    K,M=lift(ks),lift(ms)
    shifted=[k+shift*m for k,m in zip(ks,ms)]
    lu=splu(shifted[0])
    def solve(rhs):
        x=rhs.reshape(5,N).copy()
        for i in range(5):
            for j in range(1,i+1):
                x[i]-=shifted[j]@x[i-j]
            x[i]=lu.solve(x[i])
        return x.ravel()
    Q=np.zeros((5*N,order),order='F')
    Q[:N,0]=r/scale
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
    A=-la.solve(Q.T@mQ,Q.T@(K@Q))-lam*np.eye(Q.shape[1])
    end=np.array([l@mQ[j*N:(j+1)*N] for j in range(5)])*scale
    raw=np.array([end@la.expm(t*A)[:,0] for t in 2*np.pi*us/eps]).T
    moments=raw/raw[0]
    odd=np.max(abs(moments[[1,3]]))
    k2=2*moments[2]
    k4=24*(moments[4]-.5*moments[2]**2)
    return raw[0],k2,k4/k2,odd

def measurements(mesh,quick=False):
    us=np.array([.35,.5,.75,1.,1.25,1.5,2.,2.5,3.,4.,5.,6.])
    base=mesh.model(1.)
    eps=np.sqrt(mesh.ell)
    lam,gap,pairerr,r,l=spectral(base)
    # Weight each endpoint by a smooth acceptance probability. In the limit
    # it converges strongly to the bulk projection on the slow subspace.
    filter_=np.ones(mesh.size)
    for side in mesh.rings:
        filter_[side]=np.repeat(shape(mesh.rg-mesh.w/2+.5),mesh.nt)
    stationary_core=(l*filter_)@(base.mat('M')@r)
    # In this gauge half of a crossing is counted near each outer arm.
    saved=mesh.primitive.copy()
    mesh.primitive=np.repeat(shape(.5+mesh.w/2-mesh.rg)/2.,mesh.nt)
    gate=mesh.model(1.)
    mesh.primitive=saved
    m2,m4=local_moment(2),local_moment(4)
    for tag,mod,end in [('split',gate,1.),('fixed',base,1.),('bridge',base,filter_)]:
        obs=projected(mod,us,lam,r*end,l*end,36,max(.004,2.7*eps))
        ref=projected(mod,us,lam,r*end,l*end,30,max(.006,2.*eps))
        for j,u in enumerate(us):
            if tag=='bridge':
                proba=(1+np.exp(-2*u))/4
                k2=u*np.tanh(u)/4
                ratio=(1+6*u/np.sinh(2*u))/4
            elif tag=='split':
                proba=1.
                k2=u/4
                ratio=.25
            else:
                proba=1.
                k2=u/4+m2
                ratio=(u/16+m4-1.5*m2*m2*(1-np.exp(-2*u)))/k2
            yield dict(ell=mesh.ell,n=mesh.n,nodes=mesh.size,kind=tag,u=u,eps=eps,
                       gap_scaled=gap,gap_target=1/np.pi,dual_gap=pairerr,
                       stationary_core=stationary_core,core_target=.5,
                       proba=obs[0][j],proba_target=proba,
                       k2=obs[1][j],k2_target=k2,ratio=obs[2][j],ratio_target=ratio,
                       krylov_change=abs(obs[2][j]-ref[2][j]),odd_max=obs[3])

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('gates.csv'))
    args=ap.parse_args()
    ns=[4,6] if args.quick else [4,6,8]
    ells=[.01,1e-5] if args.quick else [.03,.01,.003,.001,.0003,.0001,3e-5,1e-5,3e-6,1e-6]
    start=time.perf_counter()
    print('m2,m4',local_moment(2),local_moment(4))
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
                    if row['u']==1.:
                        print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} "
                              f"{row['kind']} gap={row['gap_scaled']:.6g} "
                              f"core={row['stationary_core']:.6g} "
                              f"P={row['proba']:.6g} v {row['proba_target']:.6g} "
                              f"k2={row['k2']:.6g} v {row['k2_target']:.6g} "
                              f"R={row['ratio']:.6g} v {row['ratio_target']:.6g} "
                              f"dk={row['krylov_change']:.1e} odd={row['odd_max']:.1e}",flush=True)
if __name__=='__main__':
    main()
