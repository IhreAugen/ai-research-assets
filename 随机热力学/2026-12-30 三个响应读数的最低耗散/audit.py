"""Reload, compare and adversely perturb every output table."""
import csv
import json
import math
import numpy as np
from flint import arb
from model import (HERE, report, threshold, f, tangent, peak, interpolate,
                   float_solution, two)
from intervals import check
import mpmath as mp
from finite import full

counts=dict(amplitudes=390,contact=432,curves=1503,design_boxes=137,extra=168,
            fixed_boxes=42,fourth=9,placement=137,rounded=12,stress=10,
            tilt=594,witness=2709)
def get(t):
    with (HERE/(t+'.csv')).open(encoding='utf8') as g:
        rows=list(csv.DictReader(g))
    assert len(rows)==counts[t] and len({tuple(r.values()) for r in rows})==len(rows)
    return rows

def read(t):
    return json.loads((HERE/(t+'.json')).read_text(encoding='utf8'))

data={t:get(t) for t in counts}
designs={r['ppm']:r for r in data['design_boxes']}
def value(s):
    x=arb(s)
    assert x.is_finite()
    return float(x)
def near(x,y,tol=1e-10):
    assert math.isfinite(x) and math.isfinite(y)
    assert abs(x-y)<=tol*(1+abs(x)+abs(y)),(x,y)
def numbers(x,*n):
    return [float(x[k]) for k in n]
sets={'original':(.5,1.,2.),'lossless':(3.,6.,12.),'broad':(.5,3.5,100.)}

def inspect(t,r):
    if t in ('stress','amplitudes'):
        R,b,m,rho,c,u,j,v,trial=numbers(r,'r','b','m','rho','c','u','j','t','trial')
        assert 0<R<1 and b>0 and c>0 and m>0 and rho>0 and v>0 and abs(u)<1
        g=math.sqrt(R*rho)
        A=np.array([[1,2*g,0],[0,b,j*(1+u)],[0,j*(u-1),c]])
        D=(A+A.T)/2
        assert np.linalg.eigvalsh(D)[0]>0
        near(np.trace(np.linalg.solve(D,A@A.T)-A),trial)
        near((1-u*u)*j*j,m)
        near(b-R*rho-u*u*j*j/c,v)
        near(float(full(mp.mpf(R))),float(r['full']),2e-12)
        assert trial<=float(r['full'])+1e-11
        x=sets['original'] if t=='stress' else numbers(r,'a','w','d')
        for p in x:
            near((p+b+m/(c+p))/rho,f(p),5e-13)
        assert float(r['lambda_min'])>0 and float(r['response_error'])<1e-14
    if t=='tilt':
        rr,c,u,v,p,h=numbers(r,'r','c','u','cost','optimum','chosen')
        C,E,F,b,m,rho=float_solution(sets['original'],0)
        near(C,c)
        P,H,_,_=two(b,m,rho,c,rr)
        near(p,P)
        near(h,H)
        w=m/(c*(1-u*u))
        near(v,rr*rho+w+(rr*rho+(rr*rho-u*w)**2+c*w)/(b-rr*rho-u*u*w))
        assert v>=p-1e-12
    if t=='contact':
        e,z,k,l,a,w,d,m=numbers(r,'hidden','compressed','contact','one_pole',
                                 'cap_a','cap_w','cap_d','variance')
        assert e+1e-10>=k and k+1e-10>=l>=0 and e+1e-10>=z and m>=0
        assert abs(w)<1e-10 and min(a,d)>-1e-10 and float(r['residual'])<1e-9
    if t=='extra':
        e,k,l,h,q=numbers(r,'true_cost','perturbed_limit','slack','h','ratio')
        near(e-k,l,1e-13)
        near(q*h*h,l,1e-13)
        assert l>=-1e-12 and h>0
        if r['mode']=='silent':
            near(e,k)
    if t in ('fixed_boxes','curves','rounded'):
        x=numbers(r,'a','w','d') if t=='rounded' else sets[r.get('name',r.get('design'))]
        e=float(r['epsilon']) if t=='curves' else int(r['ppm'])/1e6
        p=float_solution(x,e)
        for j,label in enumerate(('c','energy','linear','b','m','rho') if t=='fixed_boxes'
                         else (('c','limit','slope') if t=='rounded' else
                                      ('c','limit','right_slope','b','m','rho'))):
            near(p[j],value(r[label]),2e-11)
        if t!='rounded':
            assert int(r['active'])==int(e<threshold(*x))
        if t=='curves':
            old=float(r['old_bound'])
            assert 0<=old<=p[1]+1e-11
            a,w,d=x
            if p[1]>0:
                near(((d-w)*f(a)/(1+old/(8*a))+(w-a)*f(d)/(1+old/(8*d)))/
                     (d-a)/(1+e),f(w)/(1-e))
    if t in ('placement','design_boxes'):
        e=int(r['ppm'])/1e6
        a,w,c=[value(r[k]) for k in ('a','w','c')]
        assert a>0 and w>a and 1>c>0
        near(peak(a,w,c),2*e/(1-e),1e-13)
        near(2/(w-a),1/(w+c)+2*(w+1)/((w+1)**2+1),1e-13)
        b,m=tangent(a,c)
        near(a*w,c*c*(1+(a+w+2*c)/b+m/b**2),1e-13)
        E=m*(1/b+1/c)
        if t=='placement':
            near(float(r['optimum']),E,1e-13)
            for d in (10,100,1000):
                y=float(r['rate'+str(d)])
                near(y,float_solution((a,w,d),e)[1])
                assert 0<=y<E
        else:
            assert value(r['inclusion_bound'])<1e-52
            assert r['region']==('four_improves' if peak(a,0,c)>2*e/(1-e)
                                  else 'three_suffice_in_limit')
            near(value(r['supremum']),E,1e-13)
    if t in ('witness','fourth'):
        e=int(r['ppm'])/1e6
        z=designs[r['ppm']]
        a,w,c,b,m=[value(z[k]) for k in ('a','w','c','b','m')]
        if t=='fourth':
            s=value(r['probe'])
            err=value(r['relative_error'])
            assert 0<s<a
            assert int(r['improvement'])==int(err< -e)
        else:
            s,err,n=numbers(r,'rate','error','ratio')
            near(err,n*e,1e-13)
        near(err,(1+e)/(1+peak(a,s,c))-1,1e-13)

for t,rows in data.items():
    for row in rows:
        inspect(t,row)
def reject(test):
    try:
        test()
    except (AssertionError,ValueError,ArithmeticError):
        return
    raise RuntimeError('A negative control passed')
cases=[]
def alter(t,key,v):
    r=data[t][0].copy()
    r[key]=str(v)
    reject(lambda:inspect(t,r))
    cases.append(t+'/'+key)

for t,fields in dict(amplitudes=['trial','j','t','a','full'],stress=['rho','lambda_min','u'],
                     tilt=['cost','optimum','chosen'],contact=['hidden','variance','cap_w'],
                     extra=['slack','true_cost','ratio'],curves=['limit','old_bound','rho'],
                     design_boxes=['c','supremum','inclusion_bound'],placement=['w','rate1000'],
                     rounded=['limit','a'],fixed_boxes=['energy','c','active'],
                     witness=['ratio','error'],fourth=['relative_error','probe']).items():
    for k in fields:
        alter(t,k,-9 if k in ('variance','hidden','lambda_min') else 83)
for f0 in (lambda:interpolate((.5,1.,2.),(1.,2.,4.)),
           lambda:two(1.,1.,1.,1.,1.),lambda:check(None,perturb=True)):
    reject(f0)
cases+=['zero_curvature','singular_mobility','displaced_transition']
cross=read('transition')
assert value(cross['inclusion_bound'])<1e-52
assert arb('.01755896232931463')<arb(cross['epsilon'])<arb('.01755896232931464')
assert read('identities')['checked']==27
assert read('physical')['trials']==400
report('audit',dict(rows=sum(counts.values()),counts=counts,
                    rejected=len(cases),cases=cases))
print('Reloaded',sum(counts.values()),'rows, rejected',len(cases),'mutations')
