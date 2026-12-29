"""Scalar lemma used in the graph-independent bound.
All accepted tests use real balls or exact rational comparisons. No simulation.
"""
from functools import lru_cache
from flint import arb as B,fmpq as Q,ctx
from order import pair,emit,record,grid
ctx.prec=256
C=Q(223,100)
def num(t):
    return (t-1)*t.log()
def cost(t):
    return t-1-t.log()
def beta(t):
    return t.log()-1+1/t
def loss(z):
    """L(z) and L'(z); integrated area of a weighted quadrant."""
    if not z:
        return B(0),B(1)
    a=z.sqrt()
    p=B.pi()
    y=(1+p)*z.expm1()+2*p.sqrt()*z.exp()*a.erf()-4*a-p*z
    return y,y+1+4*a+p*z
def candidate(t):
    z=B(t)
    lo=Q(0)
    hi=Q(8)
    for _ in range(34):
        mid=(lo+hi)/2
        d=loss(B(mid))[1]
        if d<z:
            lo=mid
        else:
            assert d>z
            hi=mid
    return lo
def test_piece(x,y,z):
    assert Q(3,2)<=x<y<=64 and z>=0
    assert x>C-1
    u,v,a=B(x),B(y),B(z)
    if beta(u)<=a:
        return None
    ell=loss(a)[0]
    def margin(t):
        return B(C)*(cost(t)+t*a-ell)-num(t)
    m0=margin(u)
    m1=margin(v)
    if not (m0>0 and m1>0):
        return None
    return dict(lo=str(x),hi=str(y),eta=str(z),**pair('slack_left',m0),
              **pair('slack_right',m1),**pair('decrease',beta(u)-a))
def certify(x,y):
    z=candidate((x+y)/2)
    r=test_piece(x,y,z)
    if r:
        return [r]
    assert y-x>Q(1,10**7)
    m=(x+y)/2
    return certify(x,m)+certify(m,y)
def verify(rows):
    end=Q(3,2)
    for r in rows:
        x,y,z=(Q(r[k]) for k in ('lo','hi','eta'))
        assert x==end and r==test_piece(x,y,z)
        end=y
    assert end==64
    t=B(3)/2
    assert B(C)*cost(t)>num(t)
    assert (1+B.pi().sqrt())**2<8
    x=B(64)
    c=B(C)
    tail=c*(x*(x/8).log()-1-x.log())-num(x)
    slope=c*((x/8).log()+1-1/x)-x.log()-1+1/x
    assert tail>0 and slope>0 and B(8).log()>1
    return dict(c=str(C),pieces=len(rows),**pair('small_slack',c*cost(t)-num(t)),
         **pair('tail_slack',tail),**pair('tail_slope',slope),
         **pair('area_limit',(1+B.pi().sqrt())**2))
def scalar(n):
    m=n-2
    return 1+2*m*C*(n-1)/(m+C*(n-1))
def main():
    rows=certify(Q(3,2),Q(64))
    z=verify(rows)
    # Replaying the same comparison with the continuous optimum gives a lower
    # check on how much is lost to the numerical rounding of the scalar lemma.
    e=B(24265538)/10**8
    a,t=loss(e)
    v=num(t)/(cost(t)+t*e-a)
    assert v>B('2.22977') and v<B(C) and e<beta(t)
    z.update(pair('test_ratio',v))
    emit('pieces',rows)
    record('scalar_check',z)
    print(z)
    vals=[]
    for n in range(4,101):
        r=scalar(n)
        assert n-2<r<2*n-3
        vals.append(dict(n=n,lower=n-2,upper_old=2*n-3,upper=str(r),
                         **pair('upper_new',r)))
    emit('limits',vals)
    for n in (4,5,6,9,12,20,100):
        print(vals[n-4])
if __name__=='__main__':
    main()
