"""Independent reader for the certificate tables.

Rechecks every rational eigenvalue bracket with a full-cell product rather
than the reflection reduction. Rebuilds the upper support from the stored
multipliers. Interval endpoints in these two CSV files are treated as raw
input and are never accepted from the floating grid search.
"""
from pathlib import Path
import csv
import json
from flint import arb as A, ctx
from layers import profile,DATA
from certify import signroot, floor_at, ceil_at, signed

BASE=Path(__file__).resolve().parent
ctx.prec=256
PI=A.pi()

def read(name):
    with (BASE/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f))

def full(y,d,r):
    P,Q,R,S=A(1),A(0),A(0),A(1)
    for dx,rho in zip(d+d[::-1],r+r[::-1]):
        k=1-y*rho
        if k>0:
            t=k.sqrt()
            u=(t*dx).exp()
            c=(u+1/u)/2
            s=(u-1/u)/(2*t)
        else:
            assert k<0
            t=(-k).sqrt()
            c=(t*dx).cos()
            s=(t*dx).sin()/t
        P,Q,R,S=c*P+s*R,c*Q+s*S,k*s*P+c*R,k*s*Q+c*S
    return (P+S)/2

def lower(a,rows):
    z,d,r,k,C,n=profile(a)
    sums=A(0)
    assert {int(row['j']) for row in rows}==set(range(n+1))
    for j in range(n+1):
        c=(A(j)/n).cos_pi()
        prev=A(0)
        subtotal=A(0)
        for index,row in enumerate(t for t in rows if int(t['j'])==j):
            assert int(row['n'])==n and int(row['index'])==index
            sign=int(row['right_sign'])
            den=int(row['denominator'])
            lo=A(row['lo_numerator'])/den
            hi=A(row['hi_numerator'])/den
            assert hi>lo>prev and sign in [-1,1]
            assert sign*(full(hi,d,r)-c)>0 and sign*(full(lo,d,r)-c)<0
            subtotal+=2*(-a*hi).exp()/(z*hi)
            prev=hi
        sums+=subtotal*(A(1)/2 if j in (0,n) else 1)/n
    eps=A('1e-7')
    assert C-4*eps*z>1
    return sums-2/((2*z*n).exp()-1)-27*(-A(3)).exp()*z*k*k*eps/a

def upper(a,rows):
    if a==1:
        assert not rows
        t=A(1)/30
        w=signroot(lambda x:x/x.tanh()-2-2*t,1,3)
        u=1-2*t/w
        q=signroot(lambda x:x/(t*x).exp()-u,0,1)
        return q/q.exp()
    prev=A(0)
    last=A(1)
    total=A(0)
    for row in rows:
        # Stored balls enclose the originally used breakpoints and d.
        y=A(row['y_right'])
        h=A(row['d'])
        assert y>prev and h>0
        u=h*(h.exp()-1-h)/((h-2)*h.exp()+h+2)
        v=u+h
        c=(1/u.exp()-1/v.exp())/(1/u**2-1/v**2)
        s=c/u**2-1/u.exp()
        b=1/u.exp()-c/u-s*u
        assert u>1 and u<3 and v>3 and last>c>1/A(1).exp()
        assert (c-A(row['c'])).contains(0)
        assert (1/v.exp()-c/v-s*v-b).contains(0)
        # Integrate over a Cauchy angle; no call to the writer's vol().
        t=y.atan()
        r=prev.atan()
        total+=(c/a*(2*(t-r)+(2*t).sin()-(2*r).sin())+
                2*s*a*(y-prev)+2*b*(t-r))/PI
        prev=y
        last=c
    return total+(PI-2*t-(2*t).sin())/(a*PI*A(1).exp())

def run():
    lows=read('brackets.csv')
    ups=read('multipliers.csv')
    rec=json.loads((BASE/'layers.json').read_text(encoding='utf8'))['records']
    old=json.loads((BASE/'intervals.json').read_text(encoding='utf8'))['records']
    report={}
    assert len(lows)==242 and len(ups)==767
    for a in DATA:
        filt=lambda rows:[r for r in rows if r['a']==str(a)]
        lo=lower(a,filt(lows))
        hi=upper(a,filt(ups))
        assert hi>lo>0
        assert lo>A(rec[str(a)]['smooth_lower'])
        assert hi<A(old[str(a)]['upper']['upper'])
        assert lo>A(old[str(a)]['lower']['integral'][1])
        # One extra decimal unit is allowed for printed outward endpoints.
        report[a]=dict(roots=len(filt(lows)),multipliers=len(filt(ups)),
            error_percent_lower=signed(floor_at(50*lo,6),6),
            error_percent_upper=signed(ceil_at(50*hi,6),6),
            absolute_gap_percentage_points=signed(ceil_at(50*(hi-lo),6),6))
    print(report,flush=True)
    (BASE/'independent.json').write_text(json.dumps(dict(precision=ctx.prec,
        convention="probability of error in percent",records=report),indent=2)+'\n',
        encoding='utf8',newline='\n')

if __name__=='__main__':
    run()
