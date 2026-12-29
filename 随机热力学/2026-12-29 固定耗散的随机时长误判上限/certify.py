"""Rigorous bounds by ball arithmetic. Inputs in the table are exact rationals."""
import csv
from fractions import Fraction as Q
from flint import arb as A, ctx
ctx.prec = 352

def number(x):
    return A(x.numerator) / x.denominator

def text(x):
    return str(x.numerator) if x.denominator == 1 else str(x)

def bracket(f, lo, hi, bits=172):
    lo,hi = Q(lo),Q(hi)
    assert f(number(lo)) < 0 < f(number(hi))
    for _ in range(bits):
        m=(lo+hi)/2
        r=f(number(m))
        if r<0:
            lo=m
        elif r>0:
            hi=m
        else:
            raise ArithmeticError("uncertain root split")
    assert f(number(lo)) < 0 < f(number(hi))
    return number(lo).union(number(hi)), (lo,hi)

def zeta(M):
    assert M>1
    return bracket(lambda t: t/t.tanh()-number(M),Q(1,10**8),M+1)

def height(L):
    return bracket(lambda a: a-(a.sinh()*a.cosh()-a)/(2*a.sinh()**2)-number(L),L,L+1)

def theta(M):
    # u=2 theta/pi. Residual strictly increasing on the interior.
    assert 1<M<2
    def res(u):
        a=A.pi()*u/2
        return number(M)/2-(a+a.sin()*a.cos()+(A.pi()-2*a)*a.cos()**2)/A.pi()
    return bracket(res,0,1)

def outward(x,digits):
    unit=10**digits
    # Extract the two dyadic endpoints before decimal rounding.
    l=Q(str(x.lower().fmpq()))
    u=Q(str(x.upper().fmpq()))
    a,b=Q((l*unit)//1,unit),Q(-((-u*unit)//1),unit)
    # One extra unit shields exact dyadics at a printed endpoint.
    a-=Q(1,unit)
    b+=Q(1,unit)
    assert number(a)<x<number(b)
    def fixed(r):
        z=int(r*unit)
        return ('-' if z<0 else '')+str(abs(z)//unit)+'.'+str(abs(z)%unit).zfill(digits)
    return fixed(a),fixed(b)

def point(x,M):
    s=2*M/x
    u=number(x)
    g=number(s)
    z,zpair=zeta(M)
    w,wpair=zeta(M+s)
    L=s*(1+x)/2
    a,apair=height(L)
    # Avoid cancellation at large L by using exp(-2a).
    e=(-2*a).exp()
    V=2*e*(1-e*e-4*a*e)/(1-e)**4+2*e/(1-e)
    old=u/(1+u)
    ring=1-1/(1+2*u+(u*z.tanh())**2).sqrt()
    prices={'V':1-1/(1+u-V),'J':1-g/(2*w),'G':1-1/(1+4/g).sqrt()+u-2/g}
    ca=4*e*(a+(1-e)/2)/(1-e)**2
    ra=2*e*(a+(1-e)/(1+e))/(1-e)**2
    prices['P']=1-(1+V/(1+2*ca-ra))/(1+u)
    T=number(M+1)
    prices['F']=old-u**2/(1+u)**3*(T/(number(M)*(T.exp()+1+T)))**2
    for name,offset in [('N',Q(1)),('H',Q(4,3))]:
        t=number(M+offset)
        Af=u*t*number(offset/M)
        var=((2*t).exp()-1)/2-2*t**2
        W=t.exp()+1+2*t
        prices[name]=old-Af**2/(1+u)**2/((1+u)*var+W*Af)
    # Taper. Integral of exp(-2r) g'(r)^2 evaluated by collecting exponentials.
    t=number(M)+2
    a0=(-t).exp()
    C=(1+4*a0+a0**2)*t+3*a0**2-3
    Af=u*(((1+a0)*t-2*(1-a0))**2/number(M)-C)
    B=(1-a0**2)/2-a0*t
    D=(1-a0)**2/2
    W=2*C+(2*B*D+D**2)/a0
    R=(-a0**6/12+a0**5*(-5*t/6-number(Q(65))/72)
       +a0**4*(t**3/3-t**2/4-31*t/24+number(Q(11))/288)
       +a0**3*(-t**2-t/3+number(Q(11))/9)
       +a0**2*(t+number(Q(1))/36)-23*a0/72+number(Q(5))/288)
    Ef=R/a0**2-2*C**2
    assert Af>0 and Ef>0 and W>0
    prices['T']=old-Af*Af/(1+u)**2/((1+u)*Ef+W*Af)
    if M<2:
        t,tpair=theta(M)
        t*=A.pi()/2
        c=4/g*t.cos()**2
        d=(1+4/g).sqrt()
        prices['C']=1-2/A.pi()*((t.tan()/d).atan()/d+(A.pi()/2-t)/(1+c))
    else:
        tpair=None
        prices['C']=old
    assert V>0 and ring>0 and prices['V']<old
    choice=min(prices,key=lambda k:Q(str(prices[k].upper().fmpq())))
    best=prices[choice]
    assert all(ring<r for r in prices.values())
    assert ring<best<old
    # Use independently certified roots, not finite-precision floats, for the cap.
    assert all(k==choice or best<r for k,r in prices.items())
    row={'x':text(x),'M':text(M),'s':text(s),'active':choice}
    for k,bs in (('z',zpair),('w',wpair),('a',apair),('u',tpair)):
        row[k+'_left'],row[k+'_right'] = ('','') if bs is None else tuple(map(text,bs))
    for k,item in dict(ring=ring,cap=best,old=old,**prices,gain=old-best,width=best-ring).items():
        row[k+'_lo'],row[k+'_hi']=outward(item,40)
    row['error_percent_lo']=outward(50*ring,8)[0]
    row['error_percent_hi']=outward(50*best,8)[1]
    return row

def grid():
    for x in map(Q,('1/4','1/2','1','2','4','10','20','50','100','250')):
        for M in map(Q,('10001/10000','101/100','21/20','11/10','5/4','3/2','19/10','2','5/2','4')):
            yield x,M
    for j in range(1,151):
        yield Q(1),Q(100+j,100)

def main():
    cases=list(dict.fromkeys(grid()))
    rows=[point(*pair) for pair in cases]
    with open('bounds.csv','w',encoding='utf8',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
    print(len(rows),'directed interval rows')
    for r in rows:
        if r['x'] in ('1','10','100') and r['M'] in ('10001/10000','101/100','3/2','2'):
            print(*(r[k] for k in ('x','M','active','error_percent_lo','error_percent_hi')))
if __name__=='__main__':
    main()
