"""Read independent checks only after generating numerical certificates.

The transfer matrix sign test, an independent variational approximation,
a Fourier calculation of the variance and an independent Laplace inversion
do not use intermediate output from each other. All threads are fixed by verify.py.
"""
from pathlib import Path
import csv
import json
import numpy as np
from scipy.linalg import eigvalsh
from scipy.optimize import brentq
from math import pi, exp, erfc, sqrt, atan, tanh
from circle import rates, score, invert, smooth, CONFIG
from layers import profile,DATA
from bounds import area,brown,block,spectral,ring,affinity,pair,contacts,spend,root
from flint import ctx,arb
BASE=Path(__file__).resolve().parent

def table(name,header,data):
    with (BASE/name).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header)
        w.writerows(data)

def finite_elements(a,nseg):
    """Rayleigh-Ritz in continuous piecewise linears with phase twist."""
    z0,d0,r0,k0,C0,Q=profile(a)
    z=float(z0)
    d,r=np.array(list(map(float,d0))),np.array(list(map(float,r0)))
    # Use mirrored, interface-aligned meshes. For each element y -> x,
    # boundary u(z)=exp(i*theta)*u(0) fixes both rows of the local assembly.
    counts=np.maximum(2,np.ceil(nseg*np.sqrt(d*r)/sum(np.sqrt(d*r))).astype(int))
    edges=np.repeat(d/counts,counts)
    rho=np.repeat(r,counts)
    h=np.r_[edges[::-1],edges]
    dens=np.r_[rho[::-1],rho]
    n=len(h)
    i=np.arange(n)
    j=(i+1)%n
    base=np.array([[2.,1.],[1.,2.]])/6
    grad=np.array([[1.,-1.],[-1.,1.]])
    H=base*h[:,None,None]
    D=H*dens[:,None,None]
    K=H+grad/h[:,None,None]
    assert abs(h@dens-z)<1.e-10
    acc=0.
    for t in range(Q+1):
        f=np.ones(n,dtype=complex)
        f[-1]=np.exp(1j*t*pi/Q)
        def assemble(X):
            x=np.zeros((n,n),complex)
            x[i,i]=X[:,0,0]+np.roll(X[:,1,1],1)
            x[i,j]=X[:,0,1]*f
            x[j,i]=np.conj(x[i,j])
            return x
        rates=eigvalsh(assemble(K),assemble(D),check_finite=True,driver='gvd')
        assert rates[0]>0
        acc+=sum(np.exp(-a*rates)/rates)*2/z*(.5 if t in (0,Q) else 1)/Q
    return n,acc-2/np.expm1(2*Q*z)

def fixed_cross():
    records=json.loads((BASE/'layers.json').read_text(encoding='utf8'))['records']
    rows=[]
    for a in DATA:
        param=DATA[a]
        w,v=np.array(param[1])/1000,np.array(param[2])/1000
        z=param[0]/100
        k=float(profile(a)[3])
        N=200000
        n=np.arange(1,N+1)
        coeff=k*(v@np.sinc(2*w[:,None]*n/z))
        recovered=1+2*np.sum(coeff**2/(1+(pi*n/z)**2))
        bound=2*(k*sum(v*z/(2*pi*w))*z/pi)**2/(3*N**3)
        assert -2.e-13<2-recovered<bound+2.e-13
        ref=float(records[str(a)]['step_lower'])
        last=0.
        for e in [24,48,96,192]:
            size,F=finite_elements(a,e)
            assert last<F<ref+1.e-9
            last=F
            rows.append([a,N,format(recovered,'.16g'),format(bound,'.9g'),e,size,
                         format(F,'.13g'),format(ref-F,'.8g')])
        assert ref-last<.0002
    table('variational.csv',['a','positive_modes','M_truncated','M_tail_cap','mesh',
          'degrees_of_freedom','B_Ritz_minus_alias','transfer_lower_minus_Ritz'],rows)

def old_value(a,m):
    """Solve directly in the two residence levels, not spectral separation."""
    if a<=m: return exp(-a/m)
    g=lambda y:y*exp(-a/y) if y>0 else 0.
    h=lambda y:(1+a/y)*exp(-a/y) if y>0 else 0.
    def f(l):
        u=(m-l)/(1-l)
        return h(l)+h(u)-2*(g(u)-g(l))/(u-l)
    l=brentq(f,0.,1-1.e-11,xtol=1.e-14)
    u=(m-l)/(1-l)
    return ((u-1)*g(l)+(1-l)*g(u))/(u-l)

def checks():
    data=[]
    for m in (1.005,1.1,1.5,2.,3.,4.,8.,30.):
        for a in np.unique(np.r_[np.geomspace(.001,500,51),m,m+.0001]):
            H=affinity(a,m)
            old=old_value(a,m)
            u,v,c,s,b=contacts(a,m)
            K=spectral(a,m)
            A=area(a,m)
            C=block(a,m)
            L=ring(a,m)
            residual=abs(spend(a,u,v)*2*a-(m-1))
            assert abs(H-old)<1.e-12 and residual < 2.e-10, (m,a,H,old,residual)
            assert brown(a)-5.e-12<=L<=min(K,A,H,C)+5.e-12, (a,m,L,K,C)
            assert K <= min(H,A)+5.e-12
            data.append([m,a,H,old,abs(H-old),A,C,K,L,brown(a),residual])
    table('comparison.csv',['M','a','affinity','direct_affinity','absolute_difference',
          'area','block','spectral','ring','brownian','rescaled_moment_error'],data)
    # M=2, sharp long-time coefficient and exact short-time coefficient.
    rows=[]
    for m in (1.25,2.,4.):
        for a in (1.e-5,1.e-4,1.e-3,.01,.1,5.,10.,20.,50.,100.,200.):
            if a<1:
                vals=[(1-ring(a,m))/a,2/root(m),(1-block(a,m))/a]
                regime='short'
            else:
                p=(m-1)/(2*a)
                z,t=rates(m,p,4,0)
                # One mode for every phase, conservative analytic bound at pi.
                d=p*z
                b=1-p
                kap=brentq(lambda k:k*k+2*b*k/(d*tanh(k*z/2))-1,1.e-9,1.)
                lam=2*kap/(d*tanh(kap*z/2))
                vals=[2*a*exp(-a*lam)/z/lam,(m-1)/(2*exp(1)),a*spectral(a,m)]
                assert vals[0]<=vals[-1]+1.e-11 and t.max()<=lam+1.e-10
                regime='long'
            rows.append([m,a,regime]+list(map(float,vals)))
    table('limits.csv',['M','a','regime','construction','limiting_coefficient','bound'],rows)

def single_clock():
    R=json.loads((BASE/'intervals.json').read_text(encoding='utf8'))['records']
    rows=[]
    for a,p in CONFIG.items():
        l,h=map(float,R[str(a)]['lower']['integral'])
        z,L=rates(2,p,48,128)
        r=2*np.exp(-a*L)/(z*L)
        total=r.mean(1).sum()
        w=(2/(z*L)).mean(1).sum()
        rem=2*z*(1-p)/(128*pi*pi)
        assert 1-rem<w<1
        lap=invert(a,2,p)
        assert l-1e-13<=total<=h+1e-13 and abs(lap-total)<1e-12
        pure=score(a,2,1,n=48).sum()
        assert abs(ring(a,2)-pure)<1e-13
        rows.append([a,p,z,total,lap,abs(total-lap),w,rem,pure,ring(a,2)])
    table('independent.csv',['a','p','z','B_bands','B_inverse_Laplace','difference',
           'mass_first_129','tail_cap_at_zero','pure_trace','pure_Skellam'],rows)
    rows=[]
    for a,p in CONFIG.items():
        for w in [.001,.005,.01]:
            for n in [36,72,144]:
                pe,val=smooth(a,2,p,w,n)
                rows.append([a,p,w,n,pe,val])
    table('smooth.csv',['a','p','radius','quadrature_order','recalibrated_p','B_grid'],rows)

if __name__=='__main__':
    ctx.prec=184
    checks()
    fixed_cross()
    single_clock()
