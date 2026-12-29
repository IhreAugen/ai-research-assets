"""Independent high-precision reader. No imports from certificate generation.

Read the saved endpoint brackets. Rebuild the objective using an auxiliary
resolvent differentiated by series arithmetic. Rebuild precision from
a full uncentered matrix followed by the scalar rank-one subtraction.
"""
from pathlib import Path
from flint import arb as A, arb_mat, arb_series, ctx
import csv
import json

ROOT=Path(__file__).resolve().parent
ctx.prec=1024
C=10+6*A(3).sqrt()
MSTAR=(1+A(3).sqrt())/3
P=A(29)/50
Q=A(3)/20
L=A(1)/2+(P-A(1)/2)*(2*A(3).sqrt()-3)

def read(name):
    return json.loads((ROOT/(name+'.json')).read_text(encoding='utf8'))

def table(name):
    with (ROOT/(name+'.csv')).open(encoding='utf8') as f:
        return list(csv.DictReader(f))

def precision(m,edges,lam):
    """Use C as a Laplacian plus a diagonal, not squared flux columns."""
    n=len(m)
    z=arb_mat(n,n)
    lam=A(lam)
    bulk=[lam*w for w in m]
    for i,j,f,g in edges:
        assert min(f,g)>0 and i!=j
        cross=2*f*g/(f+g)
        z[i,j]-=cross
        z[j,i]-=cross
        bias=(f-g)*(f-g)/(2*(f+g))
        bulk[i]+=cross+2*bias
        bulk[j]+=cross+2*bias
    for j,U in enumerate(bulk):
        z[j,j]=U
    inv=z.inv()
    value=sum(m[i]*m[j]*inv[i,j] for i in range(n) for j in range(n))
    assert value>0 and lam*value<1
    return 2*value/(1-lam*value)

def cycle(r,e,weight,start=0):
    traffic=weight/(r*e**2)
    return [(start+i,start+((i+1)%r),traffic*(1+e)/2,traffic*(1-e)/2) for i in range(r)]

def parallel(r,e,p,a,b,J):
    return ([p/r]*r+[(1-p)/r]*r, cycle(r,e,a)+cycle(r,e,b,r)+[(0,r,J,J)])

def bridge_integral(r,e):
    """Zero-mode of h^3/(1/c+sum h) by differentiating its first power."""
    beta=(1-e*e).sqrt()
    z=(1-e)/beta
    b=z**r
    t=1+b*b+C*r*e*(1-b*b)
    delta=(t*t-4*b*b).sqrt()
    a=(t-delta)/(2*b)
    # Hold the denominator factor fixed while perturbing the source.
    s=arb_series([1,1],prec=3)
    d=(s*s-beta*beta).sqrt()
    w=a*((s-d)/beta)**r
    g=(C-C*C*r*e*(1-b*b)/delta*(1+w)/(1-w))/d
    return 1-e**5*g[2]

def area(r,e):
    # Recover the precision correction by two uniform-source matrix tests.
    D=4*e/((1+e)/(1-e)).log()
    J=C*D*Q*(1-Q)
    first,last=Q*D,(1-Q)*D
    at=lambda p:precision(*parallel(r,e,p,first,last,J),0)
    unit=at(Q)
    assert (unit-1/D).contains(0)
    alpha=(at(2*Q)-unit)*(1-Q)*D/Q
    B=bridge_integral(r,e)
    return unit+(P-unit)*B/alpha

def compare_bound(value,raw):
    other=A(raw)
    assert other.is_finite() and other>0 and other.rad()*10**22<other
    assert (value-other).contains(0)

def separation(N,U,a,D,F,V,R):
    # Direct elimination of the sine-test rows and the cycle inequality.
    d=A.pi()*V/(2*N*D.sqrt())
    C=lambda j:((j*A.pi()/d)**2+16)**A('1.5')*d*d/(8*A(2).sqrt()*j*A.pi())
    k=(C(1)**2+C(3)**2).sqrt()/(4*(d/A.pi())**2*(1-A(1)/9))
    j=2*(C(1)+(1+(4*d/A.pi())**2)*k)
    g=(V-N*d*D.sqrt()/A.pi())/(j*A(1+2*N).sqrt()+(F+V)*k*(N/U).sqrt()/a)
    return min(R,g)**2

def zero_gaps(data):
    result={}
    w=(P-A(1)/2)/2
    for key,record in data['thresholds'].items():
        n=int(key)
        cost=separation(n,A(1),MSTAR/4,w,(P/8).sqrt(),(w*(1-MSTAR)/8).sqrt(),
                        (1-MSTAR)*w.sqrt()/2)*3/8
        compare_bound(cost,record['area_gap'])
        result[n]=cost
    assert set(result)=={2,3,4,5,6,10,20}
    return result

def low_gaps(data):
    m=A(2)/3
    l,u,p,base=contacts(A(0))
    t=lambda x:((1-x)/(1+3*x)).sqrt()
    a,b=t(l),t(u)
    c0=(1+3*(a*b)**2)/(2*a*b*(a+b))
    c0*=((1+3*a*a)*(1+3*b*b)/(16*(1+a)*(1+b)))**2
    v=m-(p*l*l+(1-p)*u*u)-(1-m)**2
    result={}
    for key,item in data.items():
        n=int(key)
        value=separation(n,A(1)/4,l*u,m,m.sqrt()/2,(v/8).sqrt(),v/(2*m.sqrt()))*c0
        compare_bound(value,item['b_gap'])
        result[n]=value
    assert set(result)=={3,4,5,6}
    return result

def high_gap(x,n):
    m=x/(2+x)
    u=m*(1-m)
    v=u-5*(1-m)**2
    S=(A(2).exp()-(-A(2)).exp())/2
    d=min(v/2,A.pi()**2*v*(5*u/(4*n))**2/2,u*(S-2)/(4*(S+2)))
    return 5*d*d/16

def check_zero():
    obj=read('certificates')
    gaps=zero_gaps(obj)
    entries=obj['models']
    assert set(entries)=={'2','3'}
    count=0
    for r in (2,3):
        models=entries[str(r)]
        assert set(models)=={'1/100','1/10','1/4','1/2','3/4','9/10','99/100','beyond_smaller_graphs'}
        for tag,row in models.items():
            if tag=='beyond_smaller_graphs':
                e=A(1)/10**12
                v=area(r,e)-L
                compare_bound(v,row['excess'])
                assert v<min(gaps[2*r-1],gaps[2*r])
                continue
            n,d=map(int,tag.split('/'))
            goal=L+(P-L)*n/d
            l,h=map(A,(row['bracket_l'],row['bracket_h']))
            assert 0<l<h<1 and area(r,l)<goal<area(r,h)
            assert h-l<A('1e-34')
            count+=1
    tiny=table('tiny')
    assert [(int(row['ring']),int(row['negative_log10_bias'])) for row in tiny]==[
        (r,i) for r in (2,3) for i in (1,2,3,4,6,8,9,10,11,12)]
    for row in tiny:
        r=int(row['ring'])
        e=A(1)/10**int(row['negative_log10_bias'])
        exact=area(r,e)-L
        assert exact>0
        compare_bound(exact,row['gap'])
        compare_bound(gaps[2*r-1],row['excluded_gap'])
        assert (exact<A(row['excluded_gap']))==bool(int(row['smaller_excluded']))
    assert len(tiny)==20 and count==14
    return count,len(tiny)

def contacts(e):
    m=A(2)/3
    k=1+2*e/((1+e)/(1-e)).log() if e>0 else A(2)
    # Solve directly in the upper contact t, using equal slopes.
    lo,hi=A(2)/3,A(4)/5
    def vals(t):
        s=(t-m)/(k*t-1)
        y=((1-s)/(1+3*s)).sqrt()
        z=((1-t)/(1+3*t)).sqrt()
        der=lambda x:(1-x)*(1+3*x)
        F1=lambda x,v:1-v+2*x*v/der(x)
        test=2*(t*(1-z)-s*(1-y))/(t-s)-F1(t,z)-F1(s,y)
        p=(t-m)/(t-s)
        return test,p,1-y*p-(1-p)*z,s
    assert vals(lo)[0]>0 and vals(hi)[0]<0
    for _ in range(795):
        center=((lo+hi)/2).mid()
        y=vals(center)[0]
        if y>0:lo=center
        else:
            assert y<0
            hi=center
    t=lo.union(hi)
    _,p,obj,s=vals(t)
    return s,t,p,obj

def check_low(rows,bounds):
    gaps=low_gaps(bounds)
    reference=contacts(A(0))[-1]
    for i,row in enumerate(rows):
        r=int(row['ring'])
        b=(1,2,3,4,6,9,12,16,20,24)[i%10]
        e=A(1)/10**b
        assert r==2+i//10 and (e-A(row['bias'])).contains(0)
        l,h,p,_=contacts(e)
        J=e**3
        assert (A(row['p'])-p).contains(0) and (A(row['bridge'])-J).contains(0)
        def test(x):
            u=p*(1/l-1)/2+x
            v=(1-p)*(1/h-1)/2-x
            cost=precision(*parallel(r,e,p,u,v,J),1)
            overlap=lambda z:1-z/(z*z+2*z+e*e).sqrt()
            value=p*overlap(u/p)+(1-p)*overlap(v/(1-p))
            return cost-4,value-reference
        a=A(row['transfer_lower'])
        z=A(row['transfer_upper'])
        assert 0<a<z and test(a)[0]<0 and test(z)[0]>0
        res=test(a.union(z))[1]
        compare_bound(res,row['gap_cap'])
        if b==24:assert res<min(gaps[2*r-1],gaps[2*r])
        assert (A(row['limit'])-reference).contains(0)
    assert len(rows)==20
    return len(rows)

def check_high(groups):
    count=0
    assert len(groups)==4
    for index,row in enumerate(groups):
        x=C if index<2 else A(27)
        assert (x-A(row['price'])).contains(0) and row['sigma']=='1/5' and row['lam']==1
        n=row['states']
        assert n==2+2*(index%2)
        exclusion=high_gap(x,n)
        compare_bound(exclusion,row['single_cycle_exclusion'])
        h=n//2
        for power,record in zip((1,2,3,4,5,6,8),row['rows'],strict=True):
            e=A(1)/10**power
            R=1/e**2
            assert record['states']==n and (A(record['bias'])-e).contains(0)
            assert (A(record['R'])-R).contains(0)
            def build(D):
                edges=cycle(n,e,D)
                r0=edges[0][2]
                s0=edges[0][3]
                def gap(J):
                    return (n-h)*(r0-s0)*(r0/s0).log()+h*(r0+J-s0)*((r0+J)/s0).log()+2*J*R-A(1)/5
                # Solve the monotone equation by bisection at the interval
                # endpoints in D. For interval data stop only at a sign bracket.
                a,z=A(0),1/(10*R)
                assert gap(a)<0 and gap(z)>0
                for _ in range(235):
                    t=((a+z)/2).mid()
                    if gap(t)<0:a=t
                    elif gap(t)>0:z=t
                    else:break
                assert gap(a)<0 and gap(z)>0 and z-a<A('1e-34')
                I=a.union(z)
                f=I/2*(1+1/(R.tanh()))
                g=I/((2*R).exp()-1)
                fs=[(i,j,v+I if i<h else v,w) for i,j,v,w in edges]+[(h,0,f,g)]
                price=precision([A(1)/n]*n,fs,1)
                cap=1-D/(D**2+2*D+e**2).sqrt()+2*(h*I+f+g)
                return price-x,cap-(1-1/(1+2*x).sqrt())
            a,b=A(record['base_lo']),A(record['base_hi'])
            assert a<b and build(a)[0]>0 and build(b)[0]<0
            cap=build(a.union(b))[1]
            compare_bound(cap,record['gap_cap'])
            if power==8:assert cap<exclusion
            count+=1
    assert count==28
    return count

def verify():
    n,j=check_zero()
    cutoff=read('cutoff')
    count=check_low(cutoff['low']['rows'],cutoff['low']['exclusions'])
    high=check_high(cutoff['high'])
    answer=dict(precision=ctx.prec,zero_targets=n,zero_limits=j,lower_cutoff=count,
                upper_cutoff=high,exclusions=15,brackets_and_bounds_rechecked=True)
    print(answer,flush=True)
    (ROOT/'recheck.json').write_text(json.dumps(answer,indent=2)+'\n',encoding='utf8',newline='\n')

if __name__=='__main__':
    verify()
