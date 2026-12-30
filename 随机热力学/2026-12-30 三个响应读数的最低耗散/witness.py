"""Check the entire positive-rate witness, as distinct from a finite triple."""
from fractions import Fraction as Q
from model import table, peak, tangent, f, HERE
import csv
from flint import arb,ctx
from intervals import fixed, ball, dec

def run():
    ctx.prec=384
    data=[]
    exact=[]
    with (HERE/'design_boxes.csv').open(encoding='utf-8') as fh:
        rows={int(r['ppm']):r for r in csv.DictReader(fh)}
    for i in (1000,5000,10000,17550,17560,20000,30000,50000,80000):
        e=ball(Q(i,10**6))
        a,w,c=(arb(t,'1e-51') for t in rows[i]['center'].split())
        b,m=tangent(a,c)
        excess=peak(a,arb(0),c)-2*e/(1-e)
        assert (excess>0)==(rows[i]['region']=='four_improves')
        j=0
        y=a/2
        while excess>0 and not peak(a,y,c)>2*e/(1-e):
            y=y/2
            j+=1
            assert j<64
        probe=(1+e)*f(y)/(y+b+m/(y+c))-1
        assert (probe< -e) if excess>0 else (probe> -e)
        exact.append(dict(ppm=i,low_limit_excess=dec(excess),probe=dec(y),
                          relative_error=dec(probe),improvement=int(excess>0)))
        for k in range(301):
            s=arb(10)**(arb(k-120)/50)
            err=(1+e)*f(s)/(s+b+m/(s+c))-1
            assert ((1+err)*(1+peak(a,s,c))-(1+e)).contains(0)
            assert err<e+arb('1e-45')
            if excess<0:
                assert err> -e
            data.append(dict(ppm=i,rate=float(s),error=float(err),
                             epsilon=float(e),ratio=float(err/e)))
    table('witness',data)
    table('fourth',exact)
    final=[]
    for i,a,w in [(1000,'1.26','5.87'),(10000,'.506','3.475'),
                  (10000,'.5','3.5'),(20000,'.3','2.8')]:
        e=ball(Q(i,10**6))
        for d in (10,100,1000):
            x=(ball(a),ball(w),arb(d))
            c,E,F,b,m,rho=fixed(x,e)
            assert E>0
            final.append(dict(ppm=i,a=a,w=w,d=d,c=dec(c),limit=dec(E),slope=dec(F)))
    table('rounded',final)
    print('Fourth-reading witnesses and rounded cases:',len(data),len(exact),len(final))
if __name__=='__main__':
    run()
