"""Check heat bounds for arbitrary time-dependent controls. Only Python standard library."""
from fractions import Fraction as F
from pathlib import Path
import csv
import json



SCALE=10**25
A,C,B=F(1,10),F(1,2),F(3,10)


def down(x):
    return F(x.numerator*SCALE//x.denominator,SCALE)


def up(x):
    return -down(-x)


def logodds(x):
    """Absolute error below 1e-21 for x in [.1,.5]. Fixed point, geometric tail."""
    assert A<=x<=C
    t=1-2*x
    z=int(t*SCALE)
    step=z*z//SCALE
    u=z
    acc=0
    for i in range(128):
        acc+=u//(2*i+1)
        u=u*step//SCALE
    return F(-2*acc,SCALE)


def positive_square(a,b):
    """Mean squared positive part of the line from a to b."""
    if a==b:
        return max(F(0),a)**2
    return (max(F(0),b)**3-max(F(0),a)**3)/(3*(b-a))


def check(z,u,lam):
    assert len(u)<=10000 and all(abs(x)<=1000 for x in lam)
    assert z[-1]==1 and len(z)==len(u)+1 and len(lam)==2
    assert all(x<y for x,y in zip(z,z[1:]))
    assert z[0]>=F(1,128) and all(A<=v<=C for v in u)
    m=1/z[0]
    dtmax=next(F(k,20) for k in range(1,131) if sum(F(k,20)**i/fact(i) for i in range(25))>m)
    kappa=F(100,73)*sum(F(r,2)/(1+F((r*dtmax)**2,9)) for r in (1,2))
    # p at each left endpoint, and heat in closed form.
    l=[logodds(v) for v in u]
    p=[[C,C]]
    heat=F()
    for v,ll,x,y in zip(u,l,z,z[1:]):
        old=p[-1]
        new=[v+(old[j]-v)*(x/y)**r for j,r in enumerate((1,2))]
        heat+=down(ll*sum(b-a for a,b in zip(old,new))/2)
        p.append(new)
    assert p[-1]==[B,B]
    # The tiny common allowance bounds all log truncations and directed roundings.
    # R[j] is the exponential average of future log odds at the right of a cell.
    R=[F(0),F(0)]
    loss=F(0)
    for i in reversed(range(len(u))):
        v,ll,x,y=u[i],l[i],z[i],z[i+1]
        ga=F(0);gb=F(0);sec=F(0)
        for j,r in enumerate((1,2)):
            a=down(F(r,2)*(v-p[i][j])/(v*(1-v)))
            b=down(F(r,2)*(ll-R[j])-lam[j]*r*y**r)
            ga+=a+b*(x/y)**r
            gb+=a*(x/y)**r+b
            sec+=r*((r+1)*abs(a)+(r-1)*abs(b))/x**2
            R[j]=down(ll+(R[j]-ll)*(x/y)**r)
        bend=sec*(y-x)**2/8
        err=bend+F(1,10**17)
        value=F()
        if v<C:
            value+=positive_square(-ga+err,-gb+err)
        if v>A:
            value+=positive_square(ga+err,gb+err)
        loss+=up((y-x)*value/(4*kappa*x))
    return heat-loss-F(1,10**16),heat+F(1,10**16), kappa


def fact(k):
    f=1
    for j in range(2,k+1):
        f*=j
    return f


def outer(x,upper=False,digits=11):
    v=(x.numerator*10**digits)//x.denominator+int(upper)
    return str(v//10**digits)+'.'+str(v%10**digits).zfill(digits)


def certify(path='pulses.json'):
    records=json.loads(Path(path).read_text(encoding='utf-8'))
    rows=[]
    for item in records:
        z,u,lam=([F(v) for v in item[k]] for k in ('z','u','lam'))
        a,b,k=check(z,u,lam)
        assert 1/z[0]==item['m']
        row=dict(m=item['m'],cells=len(u),lower=outer(a),upper=outer(b,True),
                 width=outer(b-a,True),kappa=str(k),both_endpoints='3/10')
        rows.append(row)
        print(item['m'],len(u),row['lower'],row['upper'],flush=True)
    assert [r['m'] for r in rows]==[5,8,16,32,128]
    assert all(F(r['width'])<F(1,10000) for r in rows)
    with open('heat_bounds.csv','w',encoding='utf-8',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    return rows


if __name__=='__main__':
    certify()
