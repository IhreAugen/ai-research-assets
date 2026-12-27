"""Recover the geometric invariant using only disjoint-interval
displacement pairs and the one-block radial fourth moment. The inputs here
are deterministic Galerkin predictions for the stationary observations.
"""
from bolza import *
def data():
    f=np.load(HERE/'bolza_spectrum.npz')
    return [(f[f'degree{i}'],f[f'mass{i}'],f[f'b{i}']) for i in range(2)]

def bounds(systems,shift,lcut,dt,prespec=None):
    d=4
    a,weights=spectral(systems[1],shift,lcut,1) if prespec is None else prespec[1]
    x=a*dt
    ww=12*weights
    y=-np.expm1(-x)
    lag1=ww@((y/a)**2)
    total=ww@(y/a**2)
    wt0,scalar=spectral(systems[0],shift,lcut,0) if prespec is None else prespec[0]
    v0=dt**2*(1+scalar@filterval(wt0*dt)/3)
    tr2=dt**2*(ww@filterval(x))/3
    fourth=d*(d+2)*v0+2*tr2
    # Non-overlap correlations plus correction for the single interval.
    low=np.pi/dt*(total+.5*lag1)
    high=np.pi/dt*(total+(d-2)*fourth/(8*d))
    target=np.pi*(ww@(1/a))
    # A finite Galerkin space need not preserve the pointwise rank identity.
    # Compare to the independent reference and monitor changes with the cutoff.
    exactlow=np.pi/dt*(total+.5*tr2)
    assert abs(exactlow-target)<3.e-11
    return low,high,target,lag1,total,fourth

def main():
    import sys
    fine='--fine' in sys.argv
    s=[build(112,144,k) for k in (0,1)] if fine else data()
    ref=.51986038541995901150
    with (HERE/('bolza_moments_fine.csv' if fine else 'bolza_moments.csv')).open('w',encoding='utf8',newline='') as h:
        w=csv.writer(h)
        w.writerow('L shift delta lower upper projection lag1 sumlags fourth'.split())
        for cut in ([80,96,112] if fine else [32,48,64]):
            for p in [0.,.02,.04]:
                prespec=[spectral(s[j],p,cut,j) for j in (0,1)]
                for t in [.0003,.001,.002,.005,.01,.02,.05,.1]:
                    b=bounds(s,p,cut,t,prespec)
                    w.writerow([cut,p,t,*b])
                    if t in (.001,.005,.02):
                        print('L=%d shift=%.3g, delta=%.4g: %.10f, %.10f, projected %.10f'%(cut,p,t,*b[:3]))
                        assert b[0]<b[2]<b[1]
                        if cut>=96:assert b[0]<ref<b[1]
                        if not b[0]<ref<b[1]:print('  Continuum reference outside numerical interval at this cutoff, increase L.')
if __name__=='__main__':main()
