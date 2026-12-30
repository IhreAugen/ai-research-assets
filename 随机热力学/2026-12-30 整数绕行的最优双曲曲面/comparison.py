"""Ablations of the uniform-current model and finite-collar moment diagnostics."""
from fractions import Fraction as Q
import mpmath as mp
from flint import arb,ctx
from scalar import table,scalar,val,fmt

def comparison():
    ctx.prec=288
    scalar.cache_clear()
    rows=[]
    for s in sorted({Q(j,120) for j in range(1,361)}|{Q(1,32),Q(1,16),Q(1,8),Q(5),Q(10),Q(100)}):
        x=2*arb.pi()*val(s)
        t,B,p,_,_=scalar(s)
        A=2*((1+x*x).sqrt()-1)
        flat=(2*x*x.asinh()-A)/x**2
        assert 0<B<flat<1
        rows.append([str(s)]+sum((fmt(f) for f in [B,flat,flat-B,flat/B-1]),[]))
    table("uniform",['s']+[f+q for f in ['free','fixed','difference','relative_loss']
         for q in ['_lo','_hi']],rows)
    rows=[]
    for s in [Q(1,8),Q(1,2),Q(2)]:
        x=2*arb.pi()*val(s)
        t,B,p,_,_=scalar(s)
        A=2*((1+x*x).sqrt()-1)
        M=x/t
        for j in range(161):
            u=val(Q(j,160))
            rho=((t*(u-val(Q(1,2)))).cos()/(t/2).cos())**2
            fixed=1+A*u*(1-u)
            assert rho>0 and fixed>0
            rows.append([str(s),j]+sum((fmt(v,17) for v in [rho,rho/M,fixed]),[]))
    table("profiles",["s","i_over_160","density_lo","density_hi","current_lo",
        "current_hi","fixed_density_lo","fixed_density_hi"],rows)

def diagnostic(j,sa):
    # The variable v=log(1+u/u0) resolves the near-shore peak.
    c=mp.mpf('0.25')
    ell=mp.mpf(2)**(-j)
    alpha=mp.asin(ell/c)
    w=ell/(mp.pi-2*alpha)
    u0=alpha*w/ell
    s=mp.mpf(sa.numerator)/sa.denominator
    x=2*mp.pi*s
    lo,hi=mp.mpf(0),mp.pi
    for _ in range(176):
        t=(lo+hi)/2
        if mp.tan(t/2)+t/2/mp.cos(t/2)**2<x:
            lo=t
        else:
            hi=t
    t=(lo+hi)/2
    def moment(profile):
        def integrand(v):
            u=u0*mp.expm1(v)
            return profile(u)*ell**2/w/mp.sin(alpha+ell*u/w)**2*u0*mp.exp(v)
        b=mp.log1p(1/(2*u0))
        return mp.quad(integrand,[0,b/2,b])
    def rho(u):
        return (mp.cos(t*(u-mp.mpf('0.5')))/mp.cos(t/2))**2
    p=2*t*mp.tan(t/2)
    area=moment(lambda u:1)
    areaErr=abs(area-mp.sqrt(c*c-ell*ell))
    assert areaErr<mp.mpf("1e-42")
    first=moment(lambda u:u)
    gain=moment(lambda u:rho(u)-1)
    assert first>0 and gain>0
    scale=w*mp.log(1/w)
    return [j,str(sa)]+[mp.nstr(z,19) for z in [ell,w,area,first,first/scale,
        gain,gain/(p*scale),(gain-p*scale)/w]]

def main():
    comparison()
    with mp.workdps(62):
        rows=[diagnostic(j,s) for s in [Q(1,8),Q(1,2),Q(2)]
                for j in [4,5,6,8,10,12,16,20,26,32,40,48,64,80,96,112]]
        table("moments",["j","s","ell","w","area","first","scaled_first",
            "extra_half_mass","scaled_mass","remainder_over_w"],rows)
if __name__=='__main__':
    main()
