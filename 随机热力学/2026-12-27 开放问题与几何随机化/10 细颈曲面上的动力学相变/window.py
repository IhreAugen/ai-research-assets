"""Numerical test of the rounded waist transition on the same genus-two surface.
Run from this directory with the same interpreter as surface.py.
"""
from surface import Surface, np, LinearOperator, eigs, splu, csv, argparse, Path, time

def top_pair(mesh,u,v,shift=None):
    K,M=mesh.matrices(u,v)
    if shift is None:
        shift=0.5*((u/mesh.ell)**2+(v/(2*mesh.w))**2)+.04
    lu=splu(K+shift*M)
    def lam_vec(adj):
        trans='T' if adj else 'N'
        Mt=M.T if adj else M
        A=K.T if adj else K
        op=LinearOperator(K.shape,matvec=lambda x:lu.solve(Mt@x,trans=trans),dtype=float)
        vr=np.random.default_rng(7193).normal(size=mesh.size)
        val,vec=eigs(op,k=2,which='LM',v0=vr,tol=2e-11,maxiter=4000)
        lam=shift-1/val
        j=np.argmax(lam.real)
        assert abs(lam[j].imag)<1e-7
        x=vec[:,j].real
        z=lam[j].real
        res=np.linalg.norm(A@x+z*(Mt@x))/np.linalg.norm(Mt@x)
        return z,x,res
    l1,right,err1=lam_vec(False)
    l2,left,err2=lam_vec(True)
    lam=(l1+l2)/2
    scale=left@(M@right)
    y=left[mesh.rows]*np.exp(u*mesh.da+v*mesh.db)*right[mesh.cols]
    wgt=-y*(mesh.k+lam*mesh.m)/scale
    qu=np.dot(wgt,mesh.da)
    iv=np.dot(wgt,mesh.db)
    return dict(lam=lam,dual_gap=abs(l1-l2),residual=max(err1,err2),q=qu,I=iv,
                min_sign_fraction=min(max(np.mean(z>0),np.mean(z<0)) for z in (right,left)))

def rows(ell,n,grid):
    mesh=Surface(ell,n)
    eps=np.sqrt(ell)
    for kappa,b in grid:
        u=ell*(1+kappa*eps)
        result=top_pair(mesh,u,b)
        A=4*np.pi
        g=np.cosh(b/2)/np.sqrt(np.pi*A)
        root=np.hypot(kappa,4*g)
        val=(kappa+root)/4
        derivative=(1+kappa/root)/4
        p=np.sinh(b)/(np.pi*A*root)
        yield dict(ell=ell,n=n,nodes=mesh.size,kappa=kappa,b=b,**result,
                   scaled=result['lam']/eps,scaled_target=val,
                   waist=result['q']*ell,waist_target=derivative,
                   traverse=result['I']/eps,traverse_target=p,
                   ep=2*(u*result['q']+b*result['I']))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('window.csv'))
    args=ap.parse_args()
    ns=[4,7] if args.quick else [6,10,14]
    ells=[.03,.003] if args.quick else [.03,.01,.003,.001]
    ks=[-.75,0,.75] if args.quick else np.linspace(-1.5,1.5,21)
    grid=[(k,1.2) for k in ks]+[(0.,0.),(0.,2.)]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                for row in rows(ell,n,grid):
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                    if row['kappa']==0:
                        print(f"t={time.perf_counter()-start:6.1f}s ell={ell:g} n={n} N={row['nodes']} "
                              f"b={row['b']} L={row['scaled']:.6g} vs {row['scaled_target']:.6g} "
                              f"d={row['waist']:.6g} p={row['traverse']:.6g} "
                              f"vs {row['traverse_target']:.6g} "
                              f"res={row['residual']:.1e} gap={row['dual_gap']:.1e}",flush=True)
if __name__=='__main__':
    main()
