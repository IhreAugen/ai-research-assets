"""Isolate the moving optimal design and the fourth-reading transition.

Numerical root searches are only proposals. A strict interval inclusion
or opposite signs for a strictly monotone derivative do the validation.
"""
from fractions import Fraction as Q
import mpmath as mp
from flint import arb,arb_mat,ctx
import sympy as sp
from model import (system,tangent,peak,table,report,interpolate,
                   slope,target,weak,threshold,f)

mp.mp.dps=95
ctx.prec=384

def ball(x):
    x=Q(x)
    return arb(x.numerator)/x.denominator

def dec(y):
    assert y.is_finite()
    return y.str(34)

def approx(y):
    return mp.nstr(y,78,strip_zeros=False)

def formulas(extra):
    a,w,c,e=sp.symbols("a w c e")
    xs=(a,w,c,e)
    eq=list(system(a,w,c,e))
    if extra:
        eq.append((1-c)*(1-e)*a*a-4*e*c*(1+a)**2)
    J=sp.Matrix(eq).jacobian(xs[:len(eq)])
    return sp.lambdify(xs,J.tolist(),modules="math",cse=True)

J3,J4=formulas(False),formulas(True)

def check(q,seed=None,perturb=False):
    extra=q is None
    if extra:
        z=mp.findroot(lambda a,w,c,e:(*system(a,w,c,e),
                         (1-c)*(1-e)*a*a-4*e*c*(1+a)**2),
                      (.336,2.92,.47,.0176),tol=mp.mpf('1e-84'))
        cst=[]
    else:
        e=mp.mpf(q.numerator)/q.denominator
        z=mp.findroot(lambda a,w,c:system(a,w,c,e),
                      tuple(seed),tol=mp.mpf('1e-84'),maxsteps=60)
        cst=[ball(q)]
    mid=[approx(y) for y in z]
    if perturb:
        mid[1]=approx(z[1]+mp.mpf('1e-25'))
    xs=[arb(s) for s in mid]
    box=[arb(s,'1e-51') for s in mid]
    a,w,c,e=xs+cst
    F=list(system(a,w,c,e))
    if extra:
        F.append((1-c)*(1-e)*a*a-4*e*c*(1+a)**2)
    n=len(mid)
    jac=J4 if extra else J3
    inv=arb_mat(jac(*(xs+cst))).inv()
    error=arb_mat([[int(i==j) for j in range(n)] for i in range(n)])-inv*arb_mat(jac(*(box+cst)))
    residual=inv*arb_mat([[y] for y in F])
    # Only differences from the center are enclosed.
    rad=arb('1e-51')
    gain=[sum(error[i,j].abs_upper() for j in range(n)) for i in range(n)]
    bound=[residual[i,0].abs_upper()+rad*gain[i] for i in range(n)]
    assert all(y<rad/10 for y in bound),'failed strict interval inclusion'
    a,w,c,e=box+cst
    assert w>a>0 and 1>c>0 and e>0
    b,m=tangent(a,c)
    cut=(1-c)*a*a/(2*c*(1+a)**2)-2*e/(1-e)
    assert b>0 and m>0
    energy=m*(1/b+1/c)
    assert 0<energy<2 and energy.rad()<arb('1e-40')
    if extra:
        assert cut.contains(0) and arb('0.336')<a<arb('0.337')
        region='transition'
    elif cut>0:
        region='four_improves'
    else:
        assert cut<0
        region='three_suffice_in_limit'
    row=dict(epsilon=dec(e),a=dec(a),w=dec(w),c=dec(c),b=dec(b),m=dec(m),
             supremum=dec(energy),low_excess=dec(cut),region=region,
             center=' '.join(mid),radius='1e-51',
             inclusion_bound=dec(max(x.abs_upper() for x in bound)))
    return row,z,(a,w,c,e,energy)

def fixed(x,e):
    a,w,d=x
    crit=threshold(a,w,d)
    if e>=crit:
        return (arb(0),)*6
    assert e<crit
    y=target(x,e)
    p=interpolate(x,y)
    lo,hi=arb(0),arb(1)
    while p[2]-hi*(a+w+d+hi)>0 and not slope(x,p,hi)>0:
        hi*=2
    # A bracket may start past the pole. Test feasibility at every step.
    for i in range(109):
        c=(lo+hi)/2
        t=p[2]-c*(a+w+d+c)
        if t<0:
            hi=c
            continue
        y1=slope(x,p,c)
        if y1<0 and t>0:
            lo=c
        elif y1>0 and t>0:
            hi=c
        else:
            wide=arb(c.mid(),'1e-30')
            lo,hi=wide.lower(),wide.upper()
            break
    assert 0<lo<hi and p[2]>hi*(a+w+d+hi)
    assert slope(x,p,lo)<0<slope(x,p,hi)
    c=lo.union(hi)
    E,F,b,m,rho=weak(x,p,c)
    assert b>0 and m>0 and rho>0 and E.rad()<arb('1e-23')
    for shift,obs in zip(x,y):
        assert ((shift+b+m/(shift+c))/rho).overlaps(obs)
    return c,E,F,b,m,rho

def run():
    cross,_,XX=check(None)
    print("transition",cross['epsilon'])
    # An explicit list in parts per million. Start near the equioscillation limit.
    ppm=sorted({1,10,50,100,200,250,500,750,1000,1250,1500,1750,2000,
                2250,2500,2750,3000,3250,3400,3500,3750,4000,4250,4500,4750,
                17550,17560,17570,17580,17590,93000,93500,93800,93835} |
                set(range(5000,20001,500)) | set(range(21000,93001,1000)))
    cert=[]
    curve=[]
    seed=(1.77,7.47,.999)
    last=arb(2)
    for i in ppm:
        row,z,xx=check(Q(i,10**6),seed)
        seed=tuple(z)
        a,w,c,e,E=xx
        assert last>E>0
        last=E
        assert (row['region']=='four_improves')==(e<XX[3])
        cert.append(dict(ppm=i,**row))
        r=dict(ppm=i,epsilon=float(e),a=float(a),w=float(w),c=float(c),
               optimum=float(E),excess=float((1-c)*a*a/(2*c*(1+a)**2)-2*e/(1-e)))
        for d in [10,100,1000]:
            y=fixed((a,w,arb(d)),e)[1]
            assert y<E
            r['rate'+str(d)]=float(y)
        curve.append(r)
        if i in (1000,10000,20000,90000):
            print(i,row['supremum'],float(a),float(w),r['rate100'])
    table('design_boxes',cert)
    table('placement',curve)
    ids=[]
    for name,rates in [('original',(Q(1,2),1,2)),
                       ('lossless',(3,6,12)),('broad',(Q(1,2),Q(7,2),100))]:
        z=tuple(map(ball,rates))
        for i in [0,1,100,250,500,1000,2000,3000,5000,7500,10000,10900,15000,20000]:
            ee=ball(Q(i,10**6))
            p=fixed(z,ee)
            ids.append(dict(name=name,ppm=i,critical=dec(threshold(*z)),active=int(p[1]>0),
                            **dict(zip(('c','energy','linear','b','m','rho'),map(dec,p)))))
    table('fixed_boxes',ids)
    report('transition',dict(prec_bits=ctx.prec,design_boxes=len(cert),
           finite_design_checks=3*len(cert),fixed_boxes=len(ids),**cross))

if __name__=='__main__':
    run()
