"""Rigorous scalar enclosures in the cylinder and pointwise checks of its concavity."""
import csv
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from flint import arb, fmpq, ctx

BASE=Path(__file__).resolve().parent
def table(stem,names,rows):
    rows=list(rows)
    assert len(rows) and all(len(r)==len(names) for r in rows)
    with (BASE/(stem+'.csv')).open('w',encoding='utf8',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(names)
        out.writerows(rows)
    print(stem,len(rows))

def val(q):
    q=Q(q)
    return arb(fmpq(q.numerator,q.denominator))

def fmt(a,n=21):
    d=10**n
    L=int((a*d).lower().floor().unique_fmpz())
    H=int((a*d).upper().ceil().unique_fmpz())
    assert H-L<=2
    def show(k):
        k0,k1=divmod(abs(k),d)
        return ('-' if k<0 else '')+str(k0)+'.'+str(k1).zfill(n)
    return [show(L),show(H)]

@lru_cache(maxsize=None)
def scalar(speed):
    """Input speed = x / (2 pi). Use 0 < t/pi < 1."""
    pi=arb.pi()
    x=2*pi*val(speed)
    def equation(r):
        y=pi*val(r)/2
        return y.tan()+y/y.cos()**2-x
    l,r=Q(0),Q(1)
    for _ in range(156):
        m=(l+r)/2
        a=equation(m)
        if a>0:
            r=m
        else:
            assert a<0
            l=m
    assert equation(l)<0 and equation(r)>0
    t=pi*val(l).union(val(r))
    y=t/2
    p=2*t*y.tan()
    phi=2*t*x-p
    F=phi/x**2
    deriv=2*(p-t*x)/x**3
    neg=4*y*y*y.sin()**2-(y-y.sin()*y.cos())**2
    assert 0<F<1 and deriv<0 and neg>0
    return t,F,p,deriv,neg

def run():
    ctx.prec=288
    scalar.cache_clear()
    speeds=set(Q(i,160) for i in range(1,321))|{Q(2)**j for j in range(-12,9)}
    speeds|={Q(1,k) for k in range(2,33,2)}
    names=['s']+[s+ext for s in ('t','B','P0','dF_dx','minus_curvature_factor') for ext in ('_lo','_hi')]
    rows=[]
    last=arb(1)
    for s in sorted(speeds):
        values=scalar(s)
        assert values[1]<last
        last=values[1]
        rows.append([str(s)]+sum((fmt(v) for v in values),[]))
    table("boundary",names,rows)

    tests=[]
    for g in [2,3,4,7,13]:
        K=2*g-2
        for s in [Q(1,K),Q(1,8),Q(1,2),Q(1),Q(4)]:
            for m in sorted({1,K//2,K-1,K}):
                for n in [1,2,5]:
                    for kind in (['equal','skew'] if m>1 else ['equal']):
                        d=([Q(n,m)]*m if kind=='equal' else
                           [Q(n*(m+1),2*m)]+[Q(n,2*m)]*(m-1))
                        assert len(d)==m and sum(d)==n
                        mean=scalar(s*K*n/m)[1]
                        ratio=sum(val(x)*scalar(s*K*x)[1] for x in d)/n
                        best=scalar(s)[1]
                        if kind=='skew':
                            assert ratio<mean
                        else:
                            assert ratio.overlaps(mean)
                        if m==K and n==1:
                            assert mean.overlaps(best)
                        else:
                            assert mean<best
                        tests.append([g,str(s),m,n,kind,str(d[0]),str(d[-1])]+
                            fmt(ratio)+fmt(mean)+fmt(best))
    table("cycles",['genus','s','length','turns','increments','first','rest',
        'ratio_lo','ratio_hi','jensen_lo','jensen_hi','best_lo','best_hi'],tests)
if __name__=='__main__':
    run()
