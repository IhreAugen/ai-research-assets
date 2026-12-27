"""Full waist transition profile for the collar-adapted surface."""
from adapted import Adapted,np,csv,Path,time,argparse

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--out',type=Path,default=Path('profile.csv'))
    args=ap.parse_args()
    ellset=[.01,1e-5] if args.quick else [.03,.001,1e-5,1e-6]
    ns=[4] if args.quick else [4,6,8]
    grid=np.linspace(-1.5,1.5,5 if args.quick else 25)
    b=1.2
    g=np.cosh(.6)/(2*np.pi)
    start=time.perf_counter()
    with args.out.open('w',encoding='utf8',newline='') as out:
        wr=None
        for ell in ellset:
            for n in ns:
                mesh=Adapted(ell,n)
                for k in grid:
                    model=mesh.model(1+np.sqrt(ell)*k)
                    L,d,p,gap=model.main_pair(b)
                    root=np.hypot(k,4*g)
                    row=dict(ell=ell,n=n,nodes=mesh.size,kappa=k,b=b,scaled=L,
                             scaled_target=(k+root)/4,waist=d,waist_target=(1+k/root)/4,
                             traverse=p,traverse_target=np.sinh(b)/(4*np.pi**2*root),
                             dual_gap=gap)
                    if wr is None:
                        wr=csv.DictWriter(out,fieldnames=row.keys())
                        wr.writeheader()
                    wr.writerow(row)
                    out.flush()
                print(f"t={time.perf_counter()-start:.2f}s ell={ell:g} n={n} N={mesh.size}",
                      flush=True)
if __name__=='__main__':
    main()
