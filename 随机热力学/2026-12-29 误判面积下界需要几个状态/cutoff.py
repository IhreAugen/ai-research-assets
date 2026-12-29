"""Fixed-data certificates on each side of the exponential transition."""
from flint import arb as A, arb_mat, ctx
from certify import (MSTAR,bisection,text,outward,savejson,savecsv,exclusion)

ctx.prec=896
C=10+6*A(3).sqrt()

def positive_price(mu,channels,lam):
    n=len(mu)
    Q=arb_mat(n,n)
    for i,k,f,g in channels:
        assert f>0 and g>0 and i!=k
        den=f+g
        Q[i,i]+=f*f/den
        Q[k,k]+=g*g/den
        Q[i,k]-=f*g/den
        Q[k,i]-=f*g/den
    v=arb_mat([[p] for p in mu])
    for i in range(n):
        for k in range(n):
            Q[i,k]+=lam/2*((mu[i] if i==k else 0)-mu[i]*mu[k])
    return (v.transpose()*Q.solve(v))[0,0]

def contacts(m,k):
    assert 0<m<MSTAR and k*m>1
    sq=lambda x:((1-x)/(1+3*x)).sqrt()
    def objective(l):
        u=(m-l)/(1-k*l)
        p,q=sq(l),sq(u)
        return p*q*(3*(p*p+3*p*q+q*q)+2)-1
    hi=min(A(1)/2,(1-m)/(k-1))*(1-A('1e-22'))
    l0,l1=bisection(objective,A(0),hi,641)
    l=l0.union(l1)
    u=(m-l)/(1-k*l)
    p,q=sq(l),sq(u)
    assert 0<l<m<u<1
    mass=(u-m)/(u-l)
    assert (mass/l+(1-mass)/u-k).contains(0)
    return l,u,p,q,mass,1-mass*p-(1-mass)*q

def subthreshold(m,k,lam,n):
    l,u,p,q,wt,limit=contacts(m,k)
    c=(1+3*p*p*q*q)/(2*p*q*(p+q))
    slope=c*(1+3*p*p)**2*(1+3*q*q)**2/(256*(1+p)**2*(1+q)**2)
    d=(1-l)*(1-u)*(m*k-1)/(k-1)
    assert d>0 and slope>0
    e=lam*(k-1)/4
    pars=exclusion(n,e,l*u,lam*m,(lam*m).sqrt()/2,(lam*d/8).sqrt(),d*lam.sqrt()/(2*m.sqrt()))
    pars.pop('area_gap')
    pars.update(c0_lower=slope,b_gap=slope/lam*pars['r_min']**2,contrast=d)
    return {key:text(x) for key,x in pars.items()}

def ring(start,r,d,e):
    return [(start+i,start+(i+1)%r,d*(1+e)/(2*r*e*e),d*(1-e)/(2*r*e*e)) for i in range(r)]

def certify_low(r,m,k,lam,e,j):
    target=2*m/(1-m)/lam
    sigma=(k-1)*lam
    ke=1+(k-1)*e/e.atanh()
    l,u,p,q,wt,b0=contacts(m,ke)
    limit=contacts(m,k)[-1]
    d1=wt*lam*(1-l)/(2*l)
    d2=(1-wt)*lam*(1-u)/(2*u)
    mu=[wt/r]*r+[(1-wt)/r]*r
    def price(transfer):
        fs=ring(0,r,d1+transfer,e)+ring(r,r,d2-transfer,e)+[(0,r,j,j)]
        return positive_price(mu,fs,lam)-target
    a,b=bisection(price,A(0),min(d2/3,20*j),124)
    x=a.union(b)
    assert price(a)<0 and price(b)>0 and price(x).contains(0)
    assert (2*(d1+x+d2-x)*e.atanh()/e-sigma).contains(0)
    assert 0<x<d2 and 0<wt<1
    c1=lam*wt/(d1+x)
    c2=lam*(1-wt)/(d2-x)
    free=lambda c:1-1/(1+2*c+e*e*c*c).sqrt()
    before=wt*free(c1)+(1-wt)*free(c2)
    # The tilted positive matrix gets a positive semidefinite bridge.
    # Thus b <= the value without that bridge at the RETUNED masses/flows.
    assert before>limit
    return dict(ring=r,bias=text(e),bridge=text(j),p=text(wt),t_low=text(l),t_high=text(u),
                transfer_lower=text(a,154),transfer_upper=text(b,154),D1=text(d1+x),
                D2=text(d2-x),b_free=text(before),limit=text(limit),gap_cap=text(before-limit),
                price_at_left=text(price(a)),price_at_right=text(price(b)))

def highgap(x,k,n):
    m=x/(2+x)
    u=m*(1-m)
    v=(1-m)*(m*k-1)/(k-1)
    L=4*n*(k-1)/u
    factor=4*(A(2).sinh()-2)/(A(2).sinh()+2)
    delta=min(v/2,A.pi()**2*v/(2*L**2),factor*u/16)
    assert delta>0
    return 3*delta*delta/(8*k)

def highmodel(s,x,k,lam,e,R):
    sigma=lam*(k-1)
    goal=x/lam
    j=s//2
    kappa=e.atanh()/e
    def flows(D):
        base=ring(0,s,D,e)
        a,b=base[0][2:]
        f=lambda i:2*D*kappa+2*R*i+j*((a-b+i)*((a+i)/b).log()-(a-b)*(a/b).log())-sigma
        lo=A(0)
        hi=sigma/(2*R)
        assert f(lo)<0 and f(hi)>0
        # Interval Newton encloses the unique current for each base
        # strength, without comparing rounded near-zero residuals.
        z=lo.union(hi)
        for _ in range(8):
            mid=z.mid()
            deriv=2*R+j*(((a+z)/b).log()+1-b/(a+z))
            assert deriv>0
            z=mid-f(mid)/deriv
        assert 0<z<hi and f(z).contains(0)
        rev=(-2*R).exp()
        assert 0<rev<1
        net=[(i,h,u+z if i<j else u,v) for i,h,u,v in base]
        net.append((j,0,z/(1-rev),z*rev/(1-rev)))
        return z,net
    mu=[A(1)/s]*s
    def test(D):
        return positive_price(mu,flows(D)[1],lam)-goal
    l,h=bisection(test,A(1)/(goal*5),min(A(7)/(goal*5),sigma*A(49)/(100*kappa)),134)
    assert test(l)>0 and test(h)<0
    base=l.union(h)
    I,net=flows(base)
    assert test(base).contains(0)
    # Under either direction couple until the first additional jump.
    # Its probability is at most the mean count from the stationary law.
    activity=j*I+net[-1][2]+net[-1][3]
    c=lam/base
    uncoupled=1-1/(1+2*c+c*c*e*e).sqrt()
    upper=uncoupled+2*activity/lam
    limit=1-1/(1+2*x).sqrt()
    assert upper>limit and (x is C or x>C)  # exact symbolic boundary input or strict separation
    return dict(states=s,base_lo=text(l,154),base_hi=text(h,154),bias=text(e),
        R=text(R,36),I=text(I),extra_activity=text(activity),fraction=text(2*R*I/sigma),
        b_base=text(uncoupled),b_upper=text(upper),limit=text(limit),gap_cap=text(upper-limit),
        price_at_left=text(test(l)),price_at_right=text(test(h)))

def record():
    ctx.prec=896
    lam=A(1)
    m=A(2)/3
    k=A(2)
    low=dict(sigma=1,price=4,lam=1,contacts=list(map(text,contacts(m,k))),
             exclusions={n:subthreshold(m,k,lam,n) for n in (3,4,5,6)},rows=[])
    high=[]
    dataset=[]
    for r in (2,3):
        for b in (1,2,3,4,6,9,12,16,20,24):
            e=A(1)/(10**b)
            J=e**3
            y=certify_low(r,m,k,lam,e,J)
            low['rows'].append(y)
            if b==24:
                assert A(y['gap_cap'])<A(low['exclusions'][2*r-1]['b_gap'])
                assert A(y['gap_cap'])<A(low['exclusions'][2*r]['b_gap'])
            dataset.append(['low',r*2,4,1,b,y['bias'],y['limit'],y['gap_cap'],y['bridge'],0])
    for x in (C,A(27)):
        for s in (2,4):
            trials=[]
            for b in (1,2,3,4,5,6,8):
                e=A(1)/10**b
                R=A(1)/e**2
                h=highmodel(s,x,A(6)/5,lam,e,R)
                trials.append(h)
                dataset.append(['high',s,text(x),'.2',b,h['bias'],h['limit'],h['gap_cap'],h['R'],h['fraction']])
            excl=highgap(x,A(6)/5,s)
            assert A(trials[-1]['gap_cap'])<excl
            high.append(dict(single_cycle_exclusion=text(excl),sigma='1/5',lam=1,price=text(x),states=s,rows=trials))
    savejson('cutoff',dict(precision=ctx.prec,low=low,high=high))
    savecsv('cutoff',['branch','states','x','sigma','negative_log10_bias','bias',
            'limit','gap_cap','bridge_or_half_affinity','rare_fraction'],dataset)
    print('positive-cutoff clocks',len(dataset))
    print('lower branch',low['contacts'][-1],low['rows'][-1]['gap_cap'])
    print('upper branch',high[-1]['rows'][-1]['limit'],high[-1]['rows'][-1]['gap_cap'])
if __name__=='__main__':
    record()
