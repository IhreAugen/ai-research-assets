"""Terminal count check by rational Krylov Galerkin evolution of a genus-two mesh.

The finite-element counter uses a radial primitive supported at distance <~1
from the waist (sharp=True). Terminal vectors are constant in the nodal gauge.
The interval formula enters only in the comparison columns, never in evolution.
"""
from surface import Surface, np, splu, csv, argparse, Path, time
import scipy.linalg as la

def terminal(mesh, kappa, b, times, order=22, shift=0.25):
    ell=mesh.ell
    eps=np.sqrt(ell)
    K,M=mesh.matrices(ell*(1+kappa*eps),b)
    lu=splu(K+shift*M)
    # Rational Krylov basis for the generalized matrix exponential on constants.
    Q=np.zeros((mesh.size,order),order='F')
    Q[:,0]=1/np.sqrt(mesh.size)
    for j in range(1,order):
        w=lu.solve(M@Q[:,j-1])
        for _ in (0,1):
            w-=Q[:,:j]@(Q[:,:j].T@w)
        h=np.linalg.norm(w)
        if h<1e-13:
            Q=Q[:,:j]
            break
        Q[:,j]=w/h
    k=Q.T@(K@Q)
    m=Q.T@(M@Q)
    A=-la.solve(m,k)
    return np.array([mesh.size*(m@la.expm((t/eps)*A))[0,0]/(4*np.pi) for t in times])

def coefficients(mesh,times,order=32,shift=.25):
    """Taylor coefficients by triangular block lifting of M(b) u'=-K(b) u."""
    from scipy.sparse import coo_matrix, bmat
    from math import factorial
    N=mesh.size
    w=np.exp(mesh.ell*mesh.da)
    def blocks(data):
        mats=[]
        for j in range(5):
            vals=data*w*(mesh.db**j)/factorial(j)
            x=coo_matrix((vals,(mesh.rows,mesh.cols)),shape=(N,N)).tocsc()
            x.eliminate_zeros()
            mats.append(x)
        return mats
    ks=blocks(mesh.k); ms=blocks(mesh.m)
    lift=lambda xs:bmat([[xs[i-j] if j<=i else None for j in range(5)]
                           for i in range(5)],format='csc')
    K=lift(ks); M=lift(ms)
    shifted=[k+shift*m for k,m in zip(ks,ms)]
    lu=splu(shifted[0])
    def solve(rhs):
        z=rhs.reshape(5,N).copy()
        for i in range(5):
            for j in range(1,i+1):
                z[i]-=shifted[j]@z[i-j]
            z[i]=lu.solve(z[i])
        return z.reshape(-1)
    Q=np.zeros((5*N,order),order='F')
    Q[:N,0]=1/np.sqrt(N)
    for j in range(1,order):
        w=solve(M@Q[:,j-1])
        for _ in (0,1):
            w-=Q[:,:j]@(Q[:,:j].T@w)
        h=np.linalg.norm(w)
        if h<1e-13:
            Q=Q[:,:j]
            break
        Q[:,j]=w/h
    mQ=M@Q
    A=-la.solve(Q.T@mQ,Q.T@(K@Q))
    end=mQ.reshape(5,N,Q.shape[1]).sum(axis=1)*np.sqrt(N)/(4*np.pi)
    Z=np.array([end@la.expm((t/np.sqrt(mesh.ell))*A)[:,0] for t in times]).T
    norm=Z/Z[0]
    assert abs(norm[[1,3]]).max()<1e-5
    return Z[0],2*norm[2],12*(norm[4]-.5*norm[2]**2)/norm[2]

def observations(mesh,order,shift,us,bs):
    rate=1/(2*np.pi)
    z=np.array([terminal(mesh,0,b,us/rate,order,shift) for b in bs])
    # Reflection symmetry makes the log generating function even in b.
    k=np.log(z/z[0])
    # Fit the coefficients of b^2,...,b^10 at 0. No b^0 term.
    design=np.vander(np.asarray(bs[1:])**2,N=len(bs),increasing=True)[:,1:]
    co=la.solve(design,k[1:])
    ratio=12*co[1]/co[0]
    return z[0],k[-1],2*co[0],ratio

def generate(ell,n,quick):
    mesh=Surface(ell,n,sharp=True)
    us=np.array([.4,1.,2.5,5.] if quick else [.35,.5,.75,1.,1.25,1.5,2.,2.5,3.,4.,5.,6.])
    bs=.3*np.arange(6)
    target=us/(1/(2*np.pi))
    obs=coefficients(mesh,target,order=38,shift=.24)
    alternate=coefficients(mesh,target,order=30,shift=.32)
    other=observations(mesh,24,.25,us,bs)
    for j,u in enumerate(us):
        yield dict(ell=ell,n=n,nodes=mesh.size,u=u,z=obs[0][j],z_target=np.cosh(u),
                   logmgf=other[1][j],logmgf_target=np.log(np.cosh(u*np.cosh(.75))/np.cosh(u)),
                   k2=obs[1][j],k2_target=u*np.tanh(u)/4,ratio=obs[2][j],
                   ratio_target=(1+6*u/np.sinh(2*u))/4,
                   krylov_change=abs(obs[2][j]-alternate[2][j]),
                   diff_check=abs(obs[2][j]-other[3][j]))
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('terminal.csv'))
    args=ap.parse_args()
    ns=[4,7] if args.quick else [6,10,14]
    ells=[.03,.003] if args.quick else [.03,.01,.003,.001]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                for row in generate(ell,n,args.quick):
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                    if row['u'] in [1.,5.]:
                        print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} u={row['u']} "
                              f"Z={row['z']:.5g} v {row['z_target']:.5g} "
                              f"R={row['ratio']:.6g} v {row['ratio_target']:.6g} "
                              f"delta_krylov={row['krylov_change']:.2g} finite_diff={row['diff_check']:.2g}",flush=True)
if __name__=='__main__':
    main()
