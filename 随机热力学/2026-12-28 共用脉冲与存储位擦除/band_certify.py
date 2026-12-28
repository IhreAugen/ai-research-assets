"""Outward rational certificates for the band [1,2]. No solver or floating-point imports."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import csv
import json

DEC=10**66
A=F(1,10)
B=F(3,10)
C=F(1,2)


def ceil(x):
    return -(-x.numerator//x.denominator)


@lru_cache(maxsize=30000)
def exponential(x):
    """Return a lower estimate to exp(-x), absolute error <= 1e-58 on [0,80]."""
    assert 0<=x<=80
    # Taylor at y=x/128 in [0,5/8], Horner fixed point in units 1e-66.
    y=int(x*DEC/128)
    b=DEC
    for j in range(70,0,-1):
        b=DEC-ceil(F(y*b,DEC*j))
    b=max(0,b-5)
    for i in range(7):
        b=b*b//DEC
    return F(b,DEC)


def one(data):
    s,r,weights=([F(t) for t in data[k]] for k in ('switches','rates','alpha'))
    n=len(s)
    assert len(r)==n+1==len(weights) and r[0]==1 and r[-1]==2 and 1<=n<=24
    assert min(s)>0 and s[0]<39 and all(x>y for x,y in zip(s,s[1:]))
    assert all(x<y for x,y in zip(r,r[1:]))
    alpha=[x/sum(abs(y) for y in weights) for x in weights]
    def residual(v,j=0):
        z=sum((-1)**i*exponential(v*x)*(-x)**j for i,x in enumerate(s))
        return z*(C-A)+(C-B-(C-A)*(n%2) if j==0 else 0)
    def dual(x):
        return sum(u*v*exponential(v*x) for u,v in zip(alpha,r))
    # All n-1 critical points of F are bracketed. A zero count excludes any others.
    tick=F(1,10**16)
    assert all(y-x>4*tick for x,y in zip(r,r[1:]))
    for v in r[1:-1]:
        dl,dr=residual(v-tick,1),residual(v+tick,1)
        assert dl*dr<0 and min(abs(dl),abs(dr))>F(1,10**52)
    ef=F(1,10**54)
    values=[residual(v) for v in r]
    upper=max(abs(y)+(tick*abs(residual(v,1))+20000*tick*tick if i not in (0,n) else 0)
              for i,(v,y) in enumerate(zip(r,values)))+ef
    # Use only the first n extrema. This dual has at most n-1 roots, all inside the pulse.
    assert alpha[-1]==0 and alpha[0]>0
    assert min([s[-1]]+[x-y for x,y in zip(s,s[1:])])>4*tick
    assert dual(s[0])>F(1,10**54)
    assert (-1)**(n-1)*dual(F(0))>F(1,10**54)
    for i,x in enumerate(s[1:]):
        assert (-1)**i*dual(x+tick)>F(1,10**54)
        assert (-1)**(i+1)*dual(x-tick)>F(1,10**54)
    # Even if a true zero lies to one side of the assumed one, |dual'| <= 4.
    # Integrated loss at most 2*(C-A)*tick^2 per zero.
    lower=sum(t*y for t,y in zip(alpha,values))-ef-2*n*(C-A)*tick*tick
    assert lower>0 and upper>lower
    return dict(n=n,T=str(s[0]),lower=str(lower),upper=str(upper),
                relative_width_up_1e14=ceil(10**14*(upper-lower)/lower))


def certify(path='band_pulses.json'):
    records=json.loads(Path(path).read_text(encoding='utf8'))
    rows=[one(data) for data in records]
    assert [t['n'] for t in rows]==list(range(1,17))
    with open('band_bounds.csv','w',encoding='utf-8',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    return rows


if __name__=='__main__':
    rows=certify()
    print('Verified',len(rows),'continuous-rate error intervals.')
