"""Location of the driven response midpoint in the critical window."""
from adapted import Adapted,np,csv,Path,time,argparse
from scipy.optimize import brentq

def point(ell,n):
    mesh=Adapted(ell,n)
    eps=np.sqrt(ell)
    r=1/(2*np.pi)
    scale=eps*np.log(1/ell)
    shift=8*r*r*scale
    errors=[]
    def ev(kappa):
        val=mesh.model(1+eps*kappa).main_pair(0.)
        errors.append(val[3])
        return val
    p,d,_,_=ev(0.)
    def h(k):
        return ev(k)[1]-.25
    root=brentq(h,-.35,.45,xtol=3e-11,rtol=3e-11,maxiter=60)
    return dict(ell=ell,n=n,nodes=mesh.size,pressure=p,waist=d,
                pressure_pred=r-2*r*r*scale,waist_pred=.25-r*scale/2,
                pressure_first=(r-p)/scale,pressure_coeff=2*r*r,
                entropy_first=(.5-2*d)/scale,entropy_coeff=r,
                kappa=root,kappa_pred=shift,midpoint_first=root/scale,
                midpoint_coeff=8*r*r,dual_gap=max(errors),
                midpoint_residual=(root-shift)/eps,
                entropy_residual=(2*d-.5+r*scale)/eps,
                pressure_residual=(p-r+2*r*r*scale)/eps)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('rounding.csv'))
    args=ap.parse_args()
    ns=[4] if args.quick else [4,6,8]
    ells=[.03,.001,1e-6] if args.quick else [.03,.01,.003,.001,.0003,.0001,3e-5,1e-5,3e-6,1e-6]
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ells:
            for n in ns:
                row=point(ell,n)
                if wr is None:
                    wr=csv.DictWriter(out,fieldnames=row.keys())
                    wr.writeheader()
                wr.writerow(row)
                out.flush()
                print(f"t={time.perf_counter()-start:.1f}s ell={ell:g} n={n} "
                      f"mid={row['kappa']:.6f} v {row['kappa_pred']:.6f} "
                      f"entropy={2*row['waist']:.7f} v {2*row['waist_pred']:.7f} "
                      f"L={row['pressure']:.7f} v {row['pressure_pred']:.7f} "
                      f"dual={row['dual_gap']:.2e}",flush=True)
if __name__=='__main__':
    main()
