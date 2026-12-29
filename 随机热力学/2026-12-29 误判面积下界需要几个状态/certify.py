"""Arb calculations for the sparse clocks. Base units use sigma=4, P=0.58.

Rational biases are evaluated as exact quotients and all displayed bounds
are rounded outwards. This file generates the zero-cutoff certificate.
"""
import csv
import json
from pathlib import Path
from flint import arb as A, ctx

ctx.prec=256
ROOT=Path(__file__).resolve().parent
C=10+6*A(3).sqrt()
SLOPE=2*A(3).sqrt()-3
SIG=A(4)
PRICE=A(29)/50
Q=A(3)/20
MSTAR=(1+A(3).sqrt())/3
TMIN=2/SIG+SLOPE*(PRICE-2/SIG)

def savecsv(name,header,rows):
    with (ROOT/(name+'.csv')).open('w',encoding='utf8',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)

def savejson(name,obj):
    (ROOT/(name+'.json')).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n',
        encoding='utf8',newline='\n')

def text(x,d=36):
    return A(x).str(d,radius=True)

def outward(x,k=18):
    def bottom(t):
        return int((t.lower()*10**k).floor().unique_fmpz())
    def fixed(n):
        return ('-' if n<0 else '')+str(abs(n)//10**k)+'.'+str(abs(n)%10**k).zfill(k)
    return [fixed(bottom(x)),fixed(-bottom(-x))]

def bisection(fun,l,r,n=125):
    left,right=A(l),A(r)
    if fun(left)>0 and fun(right)<0:
        test=lambda x:-fun(x)
    else:
        test=fun
    assert test(left)<0 and test(right)>0
    for _ in range(n):
        mid=((left+right)/2).mid()
        y=test(mid)
        if y<0:
            left=mid
        else:
            assert y>0, (left,right,y)
            right=mid
    assert test(left)<0 and test(right)>0 and right>left
    return left,right

def threshold(n,sigma=SIG,price=PRICE):
    """State-size obstruction in the supplement, zero cutoff."""
    W=(price-2/sigma)/2
    w=1-MSTAR
    U=sigma/4
    a=MSTAR/sigma
    D0=W
    F=(price/8).sqrt()
    V=(w*W/8).sqrt()
    r0=w*W.sqrt()/2
    return exclusion(n,U,a,D0,F,V,r0)

def exclusion(n,U,a,D0,F,V,r0):
    pi=A.pi()
    d=pi*V/(2*n*D0.sqrt())
    Cj=lambda j:((j*pi)**2+16*d*d)**A('1.5')/(8*A(2).sqrt()*j*pi*d)
    k=9*pi*pi/(32*d*d)*(Cj(1)**2+Cj(3)**2).sqrt()
    j=2*(Cj(1)+(1+16*d*d/pi**2)*k)
    jn=j*A(1+2*n).sqrt()
    r1=(V/2)/(jn+A(n).sqrt()*k*(F+V)/(a*U.sqrt()))
    assert d>0 and r0>0 and r1>0
    r=min(r0,r1)
    return dict(length=d,K=k,J=j,Jn=jn,r_star=r0,r_min=r,area_gap=3*r*r/8)

def ratios(r,e,c=C):
    assert r in (2,3) and 0<e<1 and c>0
    t=e*e
    g=t if r==2 else 8*t/(3+t)
    ar=1-1/(2/c+1+g)
    z2=((1-e)/(1+e))**r
    a=1+z2+c*r*e*(1-z2)
    delta=(a*a-4*z2).sqrt()
    v=2*z2/(a+delta)
    w=(3-t)/2
    L=w*(1+v)/(1-v)+3*r*e*v/(1-v)**2+r*r*t*v*(1+v)/(1-v)**3
    br=1-c*w+c*c*r*e*(1-z2)*L/delta
    fold=(1-1/(1+2*c+c*c*t).sqrt())/c
    assert 0<ar<1 and 0<br<1 and fold<br<fold+g
    return ar,br,fold,g

def area(r,e,sigma=SIG,price=PRICE,c=C):
    ar,br,_,_=ratios(r,e,c)
    inv=2*e.atanh()/(e*sigma)
    return inv+(price-inv)*br/ar

def design(r,e,sigma=SIG,price=PRICE,q=Q,c=C):
    d=sigma*e/(2*e.atanh())
    A0,B0,_,_=ratios(r,e,c)
    d1=q*d
    d2=(1-q)*d
    inv=1/d1+1/d2
    j=c/inv
    p=q+((price-1/d)/(inv*A0)).sqrt()
    assert 0<p<1 and j>0
    tau=1/d+(p-q)**2*inv*B0
    assert (tau-area(r,e,sigma,price,c)).contains(0)
    assert (1/d+(p-q)**2*inv*A0-price).contains(0)
    assert (2*(d1+d2)*e.atanh()/e-sigma).contains(0)
    return dict(bias=e,p=p,D1=d1,D2=d2,bridge=j,cost_coefficient=A0,
                area_coefficient=B0,tau=tau,excess=tau-(2/sigma+SLOPE*(price-2/sigma)))

def flowtable(r,e,par):
    p=par['p']
    rows=[]
    masses=[p/r]*r+[(1-p)/r]*r
    for m in range(2):
        D=par['D1' if m==0 else 'D2']
        f=D*(1+e)/(2*r*e*e)
        g=D*(1-e)/(2*r*e*e)
        for j in range(r):
            rows.append((m*r+j,m*r+(j+1)%r,f,g))
    rows.append((0,r,par['bridge'],par['bridge']))
    return masses,rows

def record():
    assert Q<1/(1+(PRICE*SIG/2-1)*(1+C/2))
    lo,hi=bisection(lambda e:2*e.atanh()/e/SIG-PRICE,A(1)/3,A(9)/10)
    star=lo.union(hi)
    report=dict(precision=ctx.prec,calibration=dict(sigma=4,P='29/50',q='3/20',
        tau_min=outward(TMIN,28),bias_at_upper=outward(star,26)),thresholds={},models={})
    for n in (2,3,4,5,6,10,20):
        report['thresholds'][n]={k:text(x) for k,x in threshold(n).items()}
    output=[]
    jumps=[]
    scan=[]
    for r in (2,3):
        block={}
        for n in [1,2,3,4,6,8,9,10,11,12]:
            e=A(1)/(10**n)
            ans=design(r,e)
            delta=ans['excess']
            assert delta>0
            ratio=delta/e**2
            cert=threshold(2*r-1)['area_gap']
            scan.append([r,n,text(e),text(delta),text(ratio),text(cert),
                        int(delta<cert)])
            if n==12:
                assert 0<delta<cert and delta<threshold(2*r)['area_gap']
                block['beyond_smaller_graphs']={k:text(v) for k,v in ans.items()}
        for num,den in [(1,100),(1,10),(1,4),(1,2),(3,4),(9,10),(99,100)]:
            goal=TMIN+(PRICE-TMIN)*num/den
            h=lambda x:area(r,x)-goal
            l,u=bisection(h,A(1)/100000,lo,122)
            assert h(l)<0 and h(u)>0 and u<star
            e=l.union(u)
            ans=design(r,e)
            assert (ans['tau']-goal).contains(0)
            assert ans['tau'].rad()<A("1e-28")
            par={k:outward(v,23) for k,v in ans.items()}
            par.update(target=outward(goal,23),
                       bracket_l=text(l,46),bracket_h=text(u,46),left_sign=-1,right_sign=1)
            block[str(num)+'/'+str(den)]=par
            output.append([r,num,den,*outward(goal,22),*outward(e,22),
                           *outward(ans['p'],22),*outward(ans['bridge'],22)])
            masses,edges=flowtable(r,e,ans)
            for idx,(i,j,f,g) in enumerate(edges):
                jumps.append([r,num,den,idx,i,j,text(masses[i],24),text(masses[j],24),
                    text(f,24),text(g,24),text(f/masses[i],24),text(g/masses[j],24)])
        report['models'][r]=block
    savejson('certificates',report)
    savecsv('targets',['ring','num','den','tau_lo','tau_hi','bias_lo','bias_hi','p_lo','p_hi','J_lo','J_hi'],output)
    savecsv('channels',['ring','num','den','label','i','j','pi_i','pi_j','flow_ij','flow_ji','rate_ij','rate_ji'],jumps)
    savecsv('tiny',['ring','negative_log10_bias','bias','gap','gap_over_bias2','excluded_gap','smaller_excluded'],scan)
    print('Certified',len(output),'targets and',len(scan),'limiting samples.')
    for r in (2,3):
        print(r,report['models'][r]['1/2']['bias'],report['models'][r]['beyond_smaller_graphs']['excess'],
              report['thresholds'][2*r-1]['area_gap'])
if __name__=='__main__':
    record()
