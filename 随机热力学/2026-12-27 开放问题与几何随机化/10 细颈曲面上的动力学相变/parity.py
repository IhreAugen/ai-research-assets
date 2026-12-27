"""Endpoint-filtered calibration-free test for two drives on the double.

Compute E[(-1)^J] by an antiperiodic boundary factor, and E[ell W/T]
by differentiating in the angular field. Neither uses a fourth derivative.
Use existing gates.csv and control.csv only for the variance and a check
on the independently computed probability of retaining a path.
"""
from gates import np,csv,Path,time,argparse,Adapted,shape,projected,spectral
from control import explicit_model,parameters
from verify import table
from adapted import bmat,la,splu,diags

def endpoint(mesh):
    accept=np.ones(mesh.size)
    for side in mesh.rings:
        accept[side]=np.repeat(shape(mesh.rg-mesh.w/2+.5),mesh.nt)
    return accept

def pair(model,controlled,parity):
    surf=model.surface
    b=1j*np.pi if parity else 0.
    M,K,H=(model.mat(key,b) for key in ['M','K','D'])
    if controlled:
        # The local process has no base angular field in the core.
        # The extra winding field is global and must include its core derivative.
        H=H+surf.ell*surf.core[2]
    if parity:
        # Relative phases on one arm differ by one full turn at the central
        # ring. At b=i*pi conjugation moves all signs onto that seam.
        q=np.zeros(surf.size)
        for z,side in zip([-1.,1.],surf.rings):
            q[side]=z*surf.primitive
        assert np.max(np.abs(endpoint(surf)*q))<1e-12
        phase=diags(np.exp(1j*np.pi*q))
        def re(X):
            v=(phase@X@phase.conj()).tocsc()
            assert np.max(abs(v.data.imag)/(1+abs(v.data)))<1e-10
            return v.real.tocsc()
        M,K,H=re(M),re(K),re(H)
    return M,K,np.sqrt(surf.ell)*H

def solve_pair(m,k,h,us,eps,lam,r,l,order,shift):
    n=m.shape[0]
    M=bmat([[m,None],[None,m]],format='csc')
    K=bmat([[k,None],[h,k]],format='csc')
    lu=splu((k+shift*m).tocsc())
    def solve(rhs):
        out=rhs.copy()
        out[:n]=lu.solve(out[:n])
        out[n:]=lu.solve(out[n:]-h@out[:n])
        return out
    scale=la.norm(r)
    Q=np.zeros((2*n,order),order='F')
    Q[:n,0]=r/scale
    for j in range(1,order):
        z=solve(M@Q[:,j-1])
        for _ in (0,1):
            z-=Q[:,:j]@(Q[:,:j].T@z)
        norm=la.norm(z)
        if norm<1e-12:
            Q=Q[:,:j]
            break
        Q[:,j]=z/norm
    mQ=M@Q
    A=-la.solve(Q.T@mQ,Q.T@(K@Q))-lam*np.eye(Q.shape[1])
    end=np.array([l@mQ[:n],l@mQ[n:]])*scale
    out=np.array([end@la.expm(s*A/eps)[:,0] for s in 2*np.pi*us]).T
    out[1]/=(2*np.pi*us)
    return out

def observations(ell,n,source,local):
    eps=np.sqrt(ell)
    mesh=Adapted(ell,n,frequency=1.-eps/np.pi if local else 1.)
    model=explicit_model(mesh) if local else mesh.model(1.)
    if local:
        r=parameters(mesh,model)[0]
        l=r
        lam=0.
    else:
        lam,_,_,r,l=spectral(model)
    mask=endpoint(mesh)
    us=np.array([x['u'] for x in source])
    obs=[]
    check=0.
    for parity in [False,True]:
        mats=pair(model,local,parity)
        args=(*mats,us,eps,lam,r*mask,l*mask)
        rv=solve_pair(*args,32,max(.004,2.7*eps))
        tv=solve_pair(*args,26,max(.006,2.*eps))
        check=max(check,np.max(abs(rv-tv)))
        obs.append(rv)
    Z=obs[0][0]
    p=obs[1][0]/Z
    d=obs[0][1]/Z
    mixed=obs[1][1]/Z
    test=np.array([x['k2'] for x in source])
    for j,u in enumerate(us):
        yield dict(ell=ell,n=n,nodes=mesh.size,u=u,kind='local' if local else 'driven',
                   parity=p[j],parity_target=1./np.cosh(u),mean=d[j],
                   mean_target=(1.-np.tanh(u)/u)/4,odd_winding=mixed[j],
                   k2=test[j],sum_rule=4.*test[j]*(1.-4.*d[j])+p[j]**2,
                   proba=Z[j],proba_check=abs(Z[j]-source[j]['proba']),
                   krylov_change=check)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('parity.csv'))
    args=ap.parse_args()
    ns=[4] if args.quick else [4,6,8]
    ells=[.03,.001,1e-6] if args.quick else [.03,.01,.003,.001,.0003,.0001,3e-5,1e-5,3e-6,1e-6]
    frames=[table(x,1080) for x in ['gates','control']]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                for local in (False,True):
                    source=[x for x in frames[local] if x['ell']==ell
                            and x['n']==n and x['kind']=='bridge']
                    for row in observations(ell,n,source,local):
                        if wr is None:
                            wr=csv.DictWriter(out,fieldnames=row.keys())
                            wr.writeheader()
                        wr.writerow(row)
                        out.flush()
                        if row['u']==1.:
                            print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} "
                                  f"{row['kind']} p={row['parity']:.6f} v {row['parity_target']:.6f} "
                                  f"d={row['mean']:.6f} v {row['mean_target']:.6f} "
                                  f"sum={row['sum_rule']:.6f} mixed={row['odd_winding']:.4g} "
                                  f"check={row['proba_check']:.1e} delta={row['krylov_change']:.1e}",flush=True)
if __name__=='__main__':
    main()
