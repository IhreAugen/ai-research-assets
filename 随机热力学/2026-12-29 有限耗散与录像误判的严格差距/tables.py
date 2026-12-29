"""Independent numerical tables for figures and secondary checks."""
import json
from math import pi, atan, exp, e, tanh, cos, sqrt
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
from audit import table,BASE
from bounds import brown,affinity,area,block,spectral,root,ring,pair
from circle import score
from layers import profile,DATA

def build():
    results=[]
    for a in np.unique(np.r_[np.geomspace(.01,120,171),[1.,2.,4.,6.]]):
        m=2.
        z=2*a/m
        alpha=affinity(a,m)
        tv=brentq(lambda x:x*tanh(a/x)-(1-alpha),1.e-15,1.)
        old=area(a,m)
        new=spectral(a,m)
        q=block(a,m)
        model=ring(a,m)
        assert 1-tv<=alpha+1.e-13 and min(1-tv,old,new,q)>=model-2.e-12
        p=min(1.,(m-1)/(2*a))
        length=root(1+(m-1)/p**2)
        trial=score(a,m,p,32,0)[0]
        results.append([a,brown(a),alpha,1-tv,old,q,new,model,trial,length,p])
    table('bounds.csv',['a','brownian','affinity','statistical','area','block','spectral',
                        'pure','ground','z','p'],results)
    rows=[]
    for m in [2.,4.,10.,100.,1000.]:
        for x in np.geomspace(.07,15,91):
            a=m*x/2
            p=min(1.,1/x)
            z=root(1+(m-1)/p**2)
            if p==1:
                lo=ring(a,m)
            else:
                d=p*z
                k=brentq(lambda k:k*k+2*(1-p)*k/(d*tanh(k*z/2))-1,1.e-10,1.)
                lam=2*k/(d*tanh(k*z/2))
                lo=score(a,m,p,48,0)[0]
                assert lo>2*exp(-a*lam)/(z*lam)-2.e-12
            val=exp(-x) if x<=1 else 1/(e*x)
            assert 0<lo<val+1.e-12
            rows.append([m,a,x,p,z,lo,val])
    table('crossover.csv',['M','a','2a_over_M','p','z','construction','ceiling'],rows)
    rows=[]
    for a in DATA:
        z,d,r,k,C,n=profile(a)
        for j,(w,y) in enumerate(zip(d,r)):
            rows.append([a,float(z),j,float(sum(d[:j])),float(sum(d[:j+1])),
                         float(y),float(w*y*2/z)])
    table('design.csv',['a','z','layer','start','end','density','mass'],rows)
    # Symbol-free checks on the integrated kernel and its ordering.
    rows=[]
    for q in [.001,.1,1,3,10,40]:
        def kernel(t):
            return (4+q*q)*.25*(1/(1+(t-q)**2)+1/(1+(t+q)**2))
        def mass(t):
            return 2*kernel(t)/(pi*(1+t*t))
        for L in [.1,.5,1,3,10,100]:
            s=quad(mass,0,L,points=[q] if q<L else None,epsabs=1.e-13,epsrel=1.e-12)[0]
            c=2/pi*(atan(L)+L/(1+L*L))
            assert s<=c+1.e-12
            rows.append([q,L,s,c,c-s])
        assert abs(quad(mass,0,q)[0]+quad(mass,q,np.inf)[0]-1)<5e-11
    table('kernel.csv',['q','cutoff','mass','ceiling','slack'],rows)
    # Check global tangent inequality at varied scales.
    rows=[]
    for d in np.geomspace(.005,1.e4,70):
        u,v,c,s,b=pair(d)
        t=np.unique(np.r_[np.geomspace(.001,1.e6,2001),u,v])
        gap=c/t+s*t+b-np.exp(-t)
        assert min(gap)>-2.e-11
        rows.append([d,u,v,c,s,b,min(gap)])
    table('supports.csv',['separation','u','v','c','s','b','sampled_minimum'],rows)
    scalar=json.loads((BASE/'intervals.json').read_text(encoding='utf8'))['records']
    output=json.loads((BASE/'independent.json').read_text(encoding='utf8'))['records']
    table('benchmark.csv',['a','affinity_percent_cap','area_percent_cap','atomic_limit_percent',
        'smooth_percent_floor','upper_percent','gap_percent_points_cap'],
        [[key,50*float(r['affinity'][1]),50*float(r['area'][1]),50*float(r['lower']['integral'][0]),
          output[key]['error_percent_lower'],output[key]['error_percent_upper'],
          output[key]['absolute_gap_percentage_points']] for key,r in scalar.items()])

if __name__=='__main__':
    build()
