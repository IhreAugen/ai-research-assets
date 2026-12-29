"""Effective upper curve for the spherical mean. Only rational arithmetic and Arb.

The bracket encloses the unique optimum of the TRIAL BOUND. The bound encloses
the geometric supremum only from above. See the supplement for the distinction.
"""
from math import comb
from tables import Ball as A, Q, emit, pair, sandwich, ctx
PI=A.pi()
def moments(p,B):
    """K0, M0 and numerator/denominator in the derivative ratio. B=p*t."""
    assert type(p) is int and p>=2 and B>0
    Y=(1+B).sqrt()
    theta=2*Y.atan()-PI/2
    if p==2:
        D=B/Y-2*theta
        N=(Y-1)**4/(Y*(Y*Y+1))
        k=((B*B/4-1)*theta+B*Y/2)/(B*B)
        m=((B+4)*theta-4*(Y-1))/B
        return 2*k,m,N,D
    # Integrals on [0,B] of b^j times 1/y, 1/(y(b+2)), theta, 1.
    # For H, integrate (b^j y)' and use (1+b)/y=y.
    n=p-3
    H=[2*(Y-1)]
    R=[theta]
    U=[B]
    I=[]
    for j in range(n+3):
        if j:
            H.append(2*(B**j*Y-j*H[-1])/(2*j+1))
            U.append(B**(j+1)/(j+1))
        R.append(H[j]-2*R[j])
        I.append(U[j]*theta-R[j+1]/(j+1))
    K=M=N=D=A(0)
    for j in range(n+1):
        W=(-1)**j*comb(n,j)/B**j
        K+=W*((I[j+2]/4-I[j])+(H[j+1]+H[j+2])/2)
        M+=W*(I[j+1]+4*I[j]-4*(H[j]+H[j+1]-U[j]))
        D+=W*(H[j+1]-2*I[j])
        N+=W*(R[j+2]+8*R[j+1]+8*R[j]-4*U[j])
    return p*(p-1)*(p-2)*K/B**3,(p-1)*(p-2)*M/B**2,N,D

def at(p,w,a):
    B=w*a/PI
    K,M,N,D=moments(p,B)
    assert 0<N<D and PI/4<K<1 and 0<M<PI/2
    return a*(2+N/D)-1, w*(1+(p-1)*K)/(2*p), PI*(p-1)*M/2

def bounds(p,w,bits=92):
    """w=v^2, a=pi*p*t/w. The two terms have opposite monotonicities."""
    left=Q(1,3)
    right=Q(1,2)
    assert at(p,w,left)[0]<0<at(p,w,right)[0]
    for _ in range(bits):
        a=(left+right)/2
        sign=at(p,w,a)[0]
        if sign<0:
            left=a
        else:
            assert sign>0
            right=a
    sl,kl,ml=at(p,w,left)
    sr,kr,mr=at(p,w,right)
    assert sl<0<sr and kr<kl and ml<mr
    return A(left),A(right),kr+ml,kl+mr

def constants(p):
    C=(1+(p-1)*PI/4)/p
    mu=A(p).sqrt()*A(Q(3,2)).gamma()*A(p).gamma()/A(Q(2*p+1,2)).gamma()
    neg=A(Q(3,2)).gamma()*A(p).gamma()/(A(p).sqrt()*A(Q(2*p-1,2)).gamma())
    slope=2*PI*(p-1)*(3*PI*p).sqrt()*neg
    quart=(p-1)/(16*PI*p*(p+1))
    harmonic=sum(Q(1,j) for j in range(1,p+1))
    wilms=(p*(p+2)-(2*p+1)*harmonic)/(p-1)
    return C,mu,PI**2*(p-1)/4,slope,quart,A(wilms)/(8*PI*p*(p+1))

def item(p,w):
    a,b,l,h=bounds(p,w)
    c,mu,roof,slope,quart,lower=constants(p)
    lead=c*w/2
    old_a=(p-1)*w/(2*(p+1))
    old_b=p*p*w/2+PI*p*(p-1)/(p+1)
    old=((old_b+p*old_a).sqrt()-old_b.sqrt())**2/(p*p)
    assert 0<lead<l<h<w/2-old and h-lead<roof and mu*mu<c and (p==2 or quart<lower)
    row={'genus':p,**pair('speed',w.sqrt()),
         **sandwich('alpha',a,b),**sandwich('t',w*a/(p*PI),w*b/(p*PI)),
         **pair('leading',lead),**sandwich('trial',l,h),
         **sandwich('excess',l-lead,h-lead),
         **sandwich('fraction',(l-lead)/roof,(h-lead)/roof),
         **sandwich('gap',w/2-h,w/2-l),**pair('centered_gap',old)}
    return row

def run():
    assert ctx.prec>=896
    gen=[2,3,4,6,10,16,24]
    vals=[]
    for p in gen+[32,50,100]:
        c,mu,r,s,q,d=constants(p)
        assert mu*mu<c<1 and s>0
        # For p=2, the published analytic lower bound coincides with q.
        assert (d-q).contains(0) if p==2 else d>q
        vals.append(dict(genus=p,**pair('stable_first',mu,16),
           **pair('stable_second',c,16),**pair('high_roof',r),
           **pair('high_slope',s),**pair('uniform_trial_quartic',q,18),
           **pair('published_quartic_floor',d,18)))
    emit("constants",vals)
    data=[]
    for p in gen:
        for v in (Q(1,64),Q(1,4),Q(1),Q(2),Q(4),Q(8),Q(16),Q(32),Q(128),Q(1024),Q(4096)):
            data.append(item(p,A(v)**2))
    emit("brackets",data)
    lines=[]
    for p in (2,4,16):
        for j in range(-32,81):
            w=PI*p*(A(2)**(Q(j,4)))
            lines.append({'index':j,**item(p,w)})
    emit('speed',lines)
    print("Rigorous enclosures",len(vals),"constant rows,",len(data)+len(lines),"speed rows")

if __name__=="__main__":
    run()
