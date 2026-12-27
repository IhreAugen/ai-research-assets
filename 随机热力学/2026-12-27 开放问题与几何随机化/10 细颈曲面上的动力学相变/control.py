"""An explicit critical drive using the collar alone.

Conjugation by the exact stationary amplitude gives an angular tilt on
the collar, the original Laplacian on the core, and two boundary mass
terms from the jumps of the radial derivative. There is no estimated
eigenfunction in the driving field or in the initial law. Eigenvalues
are calculated only as diagnostics. Component units use Delta/2.
"""
from gates import np,csv,Path,time,argparse,Adapted,shape,local_moment,projected,spectral,quad
from adapted import coo_matrix,la

def explicit_model(mesh):
    a=mesh.frequency
    ell=mesh.ell
    S=np.arctan(np.sinh(mesh.w))
    core=mesh.core
    mesh.core=[core[0],core[1],0.*core[2],0.*core[3]]
    model=mesh.model(a)
    mesh.core=core
    # Each interface contributes a positive term in -f L f^{-1}.
    vol=coo_matrix(mesh.Am*(ell*a*np.tan(a*S)/2))
    on0,on1=[r[-mesh.nt:] for r in mesh.rings]
    pad=(np.r_[on0[vol.row],on1[vol.row]],np.r_[on0[vol.col],on1[vol.col]],
         np.tile(vol.data,2),np.zeros(2*len(vol.data)))
    model.parts['K']=tuple(np.r_[x,y] for x,y in zip(model.parts['K'],pad))
    return model

def parameters(mesh,model):
    a,ell=mesh.frequency,mesh.ell
    eps=np.sqrt(ell)
    S=np.arctan(np.sinh(mesh.w))
    m=2*S
    shape0=lambda r: np.cos(a*np.arctan(np.sinh(r)))/np.cos(a*S)
    f=mesh.one.copy()
    for side in mesh.rings:
        f[side[::mesh.nt]]=shape0(mesh.rg)
    mass=model.mat('M')
    M=f@(mass@f)
    f/=np.sqrt(M)
    residual=la.norm(model.mat('K')@f)
    M0=4*np.pi+2*ell*quad(lambda r: (shape0(r)**2-1)*np.cosh(r),
                            0.,mesh.w,epsrel=1e-12)[0]
    flat=(m+np.sin(a*m)/a)/(2*np.cos(a*S)**2)
    entropy=2*ell*a*a*flat/M0
    pressure_gain=ell*(np.sin(a*m)-a*(a-1)*m)/(2*M0*np.cos(a*S)**2)
    return f,abs(M/M0-1),residual,entropy,pressure_gain/eps

def measurements(ell,n):
    us=np.array([.35,.5,.75,1.,1.25,1.5,2.,2.5,3.,4.,5.,6.])
    eps=np.sqrt(ell)
    a=1.-eps/np.pi
    mesh=Adapted(ell,n,frequency=a)
    base=explicit_model(mesh)
    f,masserror,residual,entropy,pressure_gain=parameters(mesh,base)
    lam,gap,pairerr,r,l=spectral(base)
    target_pressure=spectral(mesh.model(1.))[0]/eps
    assert np.isclose(a,mesh.frequency)
    M=base.mat('M')
    acceptance=np.ones(mesh.size)
    for side in mesh.rings:
        acceptance[side]=np.repeat(shape(mesh.rg-mesh.w/2+.5),mesh.nt)
    bulk=(f*acceptance)@(M@f)
    mesh.primitive=np.repeat(shape(.5+mesh.w/2-mesh.rg)/2.,mesh.nt)
    gate=explicit_model(mesh)
    m2,m4=local_moment(2),local_moment(4)
    for tag,mod,end in [('split',gate,1.),('fixed',base,1.),('bridge',base,acceptance)]:
        # No scalar eigenvalue correction is applied to the projected solve.
        obs=projected(mod,us,0.,f*end,f*end,36,max(.004,2.7*eps))
        ref=projected(mod,us,0.,f*end,f*end,30,max(.006,2.*eps))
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
            yield dict(ell=ell,n=n,nodes=mesh.size,kind=tag,u=u,eps=eps,
                       gap_scaled=gap,gap_target=1/np.pi,dual_gap=pairerr,
                       stationary_core=bulk,core_target=.5,
                       entropy=entropy,energy_gain_scaled=pressure_gain,
                       pressure_scaled=target_pressure,entropy_loss_scaled=target_pressure-pressure_gain,
                       mass_error=masserror,residual=residual,principal=lam/eps,
                       proba=obs[0][j],proba_target=proba,
                       k2=obs[1][j],k2_target=k2,ratio=obs[2][j],ratio_target=ratio,
                       krylov_change=abs(obs[2][j]-ref[2][j]),odd_max=obs[3])

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('control.csv'))
    args=ap.parse_args()
    ns=[4,6] if args.quick else [4,6,8]
    ells=[.01,1e-5,1e-6] if args.quick else [.03,.01,.003,.001,.0003,.0001,3e-5,1e-5,3e-6,1e-6]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                for row in measurements(ell,n):
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                    if row['u']==1. and row['kind']=='bridge':
                        print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} "
                              f"res={row['residual']:.2e} mass={row['mass_error']:.2e} "
                              f"gap={row['gap_scaled']:.6g} core={row['stationary_core']:.6g} "
                              f"cost={row['entropy']:.6g} KL={row['entropy_loss_scaled']:.3e} "
                              f"proba={row['proba']:.5f} R={row['ratio']:.6g} "
                              f"dk={row['krylov_change']:.1e} odd={row['odd_max']:.1e}",flush=True)
if __name__=='__main__':
    main()
