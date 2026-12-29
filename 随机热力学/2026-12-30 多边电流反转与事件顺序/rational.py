"""Independent rational verification of the scalar lemma, standard library only.

No logarithm, exponential, error function or floating-point arithmetic is used.
Read the interval endpoints and test fields. Rebuild all signs from scratch.
"""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

BASE=Path(__file__).resolve().parent
C=F(223,100)
N=28
def log_series(q):
    assert 1<=q<=2
    a=(q-1)/(q+1)
    assert F(0)<=a<=F(1,3)
    lo=2*sum(a**(2*j+1)/(2*j+1) for j in range(N))
    return lo,lo+2*a**(2*N+1)/((2*N+1)*(1-a*a))
L2,H2=log_series(F(2))
def lb(q):
    assert 1<=q<=64
    n=0
    while q>=2:
        n+=1
        q=q/2
    l,u=log_series(q)
    return l+n*L2,u+n*H2
def atan(q):
    assert 0<q<1
    lo=sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(12))
    return lo,lo+q**25/25
def upper_pi():
    l,h=atan(F(1,5))
    r,s=atan(F(1,239))
    assert 3<16*l-4*s<16*h-4*r<F(3141593,10**6)
    return F(3141593,10**6)
def upper_root(q):
    den=2**55
    m=isqrt(q.numerator*den**2//q.denominator)
    hi=F(m+1,den)
    assert (hi-1/F(den))**2<=q<hi**2
    return hi
PI=upper_pi()
def upper_loss(t):
    assert 0<=t<=2
    # beta integrals of 1, 4 sqrt(s), pi*s against (t-s)^k/k!
    a,b,c=t,F(8,3)*t*upper_root(t),PI*t*t/2
    tot=F(0)
    for k in range(N):
        tot+=a+b+c
        a*=t/(k+2)
        b*=2*t/(2*k+5)
        c*=t/(k+3)
    return tot+(a+b+c)/(1-t/(N+2))
def margins(x,y,s):
    assert F(3,2)<=x<y<=64 and x>C-1
    a=upper_loss(s)
    b=lb(x)[0]-1+1/x-s
    def margin(t):
        l=lb(t)[1]
        return C*(t-1-l+t*s-a)-(t-1)*l
    return b,margin(x),margin(y)
def check(rows):
    assert len(rows)==23
    x=F(3,2)
    assert C*(x-1-lb(x)[1])>(x-1)*lb(x)[1]
    minima=[]
    for r in rows:
        a,b,s=map(F,[r['lo'],r['hi'],r['eta']])
        assert a==x
        slacks=margins(a,b,s)
        for val in slacks:
            assert val>0
        minima.append(slacks)
        x=b
    assert x==64
    assert (1+upper_root(PI))**2<8 and 3*L2>1
    assert C*(x*3*L2-1-6*H2)>(x-1)*6*H2
    assert C*(3*L2+1-1/x)>6*H2+1-1/x
    v=F(9273,1000)
    base=2*(v-1)*lb(v)[0]-9*v*H2+21
    s0=2*lb(v)[0]+2-2/v-9*H2
    s1=2*lb(v)[1]+2-2/v-9*L2
    assert s0>F(2,10000) and base+s1*(8-v)>F(146,100000)
    assert 3*(7-3*H2)>7*3*H2
    return {'terms':N,'pieces':len(rows),'pi_majorant':str(PI),
            'smallest_margin_floor_1e12':min(min(r[1:])*10**12//1 for r in minima),
            'smallest_beta_floor_1e12':min(r[0]*10**12//1 for r in minima)}
def main():
    with (BASE/'pieces.csv').open(encoding='ascii') as f:
        values=check(list(csv.DictReader(f)))
    (BASE/'rational_check.json').write_text(json.dumps(values,sort_keys=True,
            indent=2)+'\n',encoding='ascii',newline='\n')
    print('rational',values)
if __name__=='__main__':
    main()
