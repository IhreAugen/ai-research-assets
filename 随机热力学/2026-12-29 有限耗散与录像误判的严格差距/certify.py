"""Interval certificates for M=2. The certificate does not import the search.

Use Arb (python-flint) on fixed rational inputs. All reported bounds are
exterior. The partial Bloch sum defines a lower witness by monotonicity.
No saved numerical input or randomness is used.
"""
import csv
import json
from pathlib import Path
from flint import arb, ctx

ctx.prec = 208
ROOT = Path(__file__).resolve().parent
A = arb
PI = A.pi()

def signroot(fn, lo, hi, steps=94):
    """Bisect between proved strict opposite signs. Monotonicity is unnecessary."""
    l, r = A(lo), A(hi)
    left, right = fn(l), fn(r)
    if left > 0 and right < 0:
        f = lambda x: -fn(x)
    else:
        assert left < 0 and right > 0, (l, r, left, right)
        f = fn
    for _ in range(steps):
        x = ((l+r)/2).mid()
        h = f(x)
        if h < 0:
            l = x
        elif h > 0:
            r = x
        else:
            assert r-l < A('1e-20') and f(l)<0 and f(r)>0
            break
    assert f(l)<0 and f(r)>0
    return l.union(r)

def length(m):
    return signroot(lambda z:z-m*z.tanh(), A(1)/1024, m+1, 158)

def text(x):
    return x.str(28, radius=True)

def floor_at(x, digits=12):
    return int((x.lower()*10**digits).floor().unique_fmpz())

def ceil_at(x, digits=12):
    return -floor_at(-x, digits)

def signed(n, digits=12):
    sign='-' if n < 0 else ''
    return sign+str(abs(n)//10**digits)+'.'+str(abs(n)%10**digits).zfill(digits)

def interval(x):
    return [signed(floor_at(x)),signed(ceil_at(x))]

def band_certificate(a, p, n, jmax):
    """Rigorous lower bound using N equal phase intervals and both endpoints."""
    b = 1-p
    z = length(1+1/p**2)
    d = z*p
    assert d*z > 4*b and 0 < p < 1
    def slow(k, c):
        h = (-k*z).exp()
        return k*k-1+2*b*k/d*(1+h*h-2*h*c)/(1-h*h)
    def fast(x,c):
        sine,cosine=x.sin_cos_pi()
        t=PI*x/z
        return cosine-d*(1+t*t)*sine/(2*b*t)-c
    rows=[]
    # Positive modes are monotone in cos(theta) in each band. Enclose
    # one-dimensional integrals with endpoint Riemann sums. At 0 or pi
    # a high root can coincide with a Dirichlet eigenvalue exactly.
    totals=[A(0) for _ in range(jmax+1)]
    for index in range(n+1):
        c=(A(index)/n).cos_pi()
        k=signroot(lambda x:slow(x,c), A(1)/2**15, A(1), 82)
        r=(1-k*k)/b
        assert r>0
        rates=[r]
        for j in range(1,jmax+1):
            if index in (0,n) and j%2 == int(index==n):
                x=A(j)
            else:
                lo=A(j)+A(1)/2**45
                hi=A(j+1)-A(1)/2**45
                x=signroot(lambda x:fast(x,c),lo,hi,60)
            rates.append((1+(x*PI/z)**2)/b)
        assert all(x<y for x,y in zip(rates,rates[1:]))
        for j,r in enumerate(rates):
            val=2*(-a*r).exp()/(z*r)
            totals[j] += val*(1 if index not in (0,n) else A(1)/2)/n
            if index in (0,n):
                rows.append((j,index,text(r),text(val)))
    # For an analytic periodic trace use the trapezoid alias bound. We
    # apply it to the WHOLE trace, adding a uniform omitted positive tail.
    # Each nonnegative winding coefficient is bounded by its a=0 value.
    # See the supplement on winding coefficients. The endpoint Riemann check below
    # also gives a lower bound without any contour or alias estimate.
    vals=[(A(rows[j][-1]), A(rows[j+jmax+1][-1])) for j in range(jmax+1)]
    riemann=sum(abs(l-h) for l,h in vals)/(2*n)
    partial=sum(totals)
    tail=(-a*(1+((jmax+1)*PI/z)**2)/b).exp()*(1+2/((2*n*z).exp()-1))
    # Direct endpoint quadrature of the integrated heat trace, evaluated
    # at a=0, has total mass coth(n*z). Aliases are bounded independently.
    alias=2/((2*n*z).exp()-1)
    # The estimate via the diagonal heat kernel uses domination by the
    # a=0 Green kernel, or the summed beginning-to-end winding bound.
    assert alias<riemann
    low=partial-alias
    high=partial+tail
    return dict(p=text(p),z=text(z),phase_panels=n,last_band=jmax,
                band_means=[text(x) for x in totals],endpoints=rows,
                direct_lower=signed(floor_at(partial-riemann)),
                partial=text(partial),positive_tail=text(tail),
                alias=text(alias),integral=[signed(floor_at(low)),signed(ceil_at(high))])

def pair(d):
    r=(-d).exp()
    u=d*(1-(1+d)*r)/(d-2+(d+2)*r)
    v=u+d
    c=(-u).exp()*(1-r)*u*u*v*v/(d*(u+v))
    s=c/(v*v)-(-v).exp()
    b=(-v).exp()-c/v-s*v
    assert u>1 and u<3 and v>3 and c>0 and s>0
    return u,v,c,s,b

def affinity(a):
    """Same two contacts, now meeting moments E X=1 and E X^2=2."""
    if a<=2:
        return (-a/2).exp()
    def equ(d):
        u,v=pair(d)[:2]
        return (u+v)*a-2*u*v-a*a
    d=signroot(equ,1,100)
    u,v=pair(d)[:2]
    l,h=a/v,a/u
    assert l<1 and h>2
    return ((h-1)*l*(-v).exp()+(1-l)*h*(-u).exp())/(h-l)

def vol(a, y):
    t=y.atan()
    return (2*t/PI,2*a*y/PI,(t+y/(1+y*y))/(PI*a))

def steps(a, start, n):
    """A monotone step multiplier. In each cell the tangent is global."""
    # The cap sum uses only rational phases y. All d values are dyadic
    # rounded from interval roots. Optimality of this choice is not needed.
    def one(y0,y1,middle,d_fixed=None):
        z=a*(1+middle*middle)
        if d_fixed is None:
            def eq(d):
                u,v=pair(d)[:2]
                return u+v-z-2*u*v/z
            assert z>4
            d=signroot(eq,1,4*z+30,76).mid()
        else:
            d=A(d_fixed)
        u,v,c,s,b=pair(d)
        V=vol(a,y1)
        W=vol(a,y0)
        x0,x1,xi=[i-j for i,j in zip(V,W)]
        val=c*2*xi+s*x1+b*x0
        return val,c,d
    y=A(start[0])/start[1]
    acc=A(0)
    cprev=A(1)
    top=None
    record=[]
    if y>0:
        ds=A(start[2])/start[3]
        val,cprev,d=one(A(0),y,A(0),ds)
        top=text(cprev)
        acc+=val
        record.append((text(y),text(d),text(cprev),text(val)))
    # Uniform in 1/(1+y) with a simple global cap on the unbounded tail.
    g=1/(1+y)
    for j in range(n-1,0,-1):
        hi=n/(g*j)-1
        val,c,d=one(y,hi,(y+hi)/2)
        assert c<cprev and c>1/A(1).exp(), (j,y,hi,d,c,cprev)
        if top is None: top=text(c)
        acc+=val
        record.append((text(hi),text(d),text(c),text(val)))
        cprev=c
        y=hi
    tail=2/A(1).exp()*(1/(2*a)-vol(a,y)[2])
    assert tail>0 and acc>0
    return dict(upper=interval(acc+tail)[1],top=top,panels=n-1+int(start[0]>0),
                tail=text(tail),raw=text(acc+tail),records=record)

def short(a):
    # A short probe and the weighted lifetime moment force
    # B(a) <= q exp(-q*a) at M=2, a<=1.
    h=A(1)/30
    z=length(2+2*h)
    H=1-2*h/z
    q=signroot(lambda x: x*(-x*h).exp()-H,0,1,100)
    assert a>=h and q*a<1
    return dict(probe=text(h),signal_cap=text(H),q=text(q),
                upper=interval(q*(-q*a).exp())[1])

def smooth(a,p,low):
    """Analytic finite-width loss for any normalized compact smooth bump."""
    z=length(1+1/p**2)
    eps=A(1)/10**7
    # M-1=p^2 (z*coth(z)-1) = 1. The smoothed quadratic
    # coefficient loses at most 4*z*eps by the Lipschitz kernel.
    den=1/p**2-4*z*eps
    assert den>1 and 2*eps<z
    pmax=1/den.sqrt()
    # Angle-averaged squared Hilbert-Schmidt translation loss. Increasing
    # the weight to the calibrated value can only improve the overlap.
    loss1=z*p**2*eps*27/A(1).exp()**3/a
    val=A(low['integral'][0])-loss1
    return dict(radius=text(eps),weight_cap=text(pmax),smearing=text(loss1),
                lower=signed(floor_at(val)))

def certify():
    records={}
    configs={1:(890,12,4),2:(495,7,7),4:(196,3,23),6:(112,2,60)}
    multipliers={2:(11,5,1192,100),4:(61,100,691,100),6:(0,1,0,1)}
    with (ROOT/'multipliers.csv').open('w',newline='',encoding='utf8') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['a','y_right','d','c','summand'])
        for aa,(num,n,jmax) in configs.items():
            a=A(aa)
            aff=affinity(a)
            dom=A(1)/a/A(1).exp()
            up=short(a) if aa==1 else steps(a,multipliers[aa],256)
            for row in up.pop('records',[]):
                writer.writerow([aa,*row])
            low=band_certificate(a,A(num)/1000,n,jmax)
            assert A(low['integral'][1])<A(up['upper'])<dom<aff
            print(aa,low['integral'],up['upper'],flush=True)
            records[str(aa)]=dict(affinity=interval(aff),area=interval(dom),upper=up,lower=low,smooth=smooth(a,A(num)/1000,low))
    (ROOT/'intervals.json').write_text(json.dumps(dict(precision=ctx.prec,M=2,
        convention='B is twice Bayes error',records=records),indent=2)+'\n',
        encoding='utf8',newline='\n')
if __name__=='__main__':
    certify()
