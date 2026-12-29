"""Independent check of the continuum enclosure by non-wrapped integer convolution.

Arb is used to bound the real inputs and the final two geometric recursions.
The convolution itself uses nonnegative integer coefficients and floor division.
"""
from fractions import Fraction as Q
from flint import arb as A, fmpz_poly as P,ctx
from recheck import table,check,a
import json
ctx.prec=320

def floor_scaled(f,unit):
    r=int((Q(str(f.lower().fmpq()))*unit)//1)
    assert f<a(Q(r+1,unit))
    return r
def law(data):
    assert len(data)==3073
    J=range(684,1259)
    T=[a(Q(j,1024)) for j in J]
    m=2*A(1).tanh()
    h=[2*t*t.tanh() for t in T]
    w=[a(Q(data[i]['raw'])) for i in J]
    off=1-sum(w)
    w[0]+=off
    d=(m-sum(z*g for z,g in zip(w,h)))/(h[-1]-h[0])
    w[0]-=d
    w[-1]+=d
    assert sum(w).contains(1) and min(w)>0
    for i,y in zip(J,w):
        check(y,data[i]['mass_lo'],data[i]['mass_hi'])
    for j,row in enumerate(data):
        assert int(row['index'])==j
        if j not in J:
            assert Q(row['raw'])==0
            check(A(0),row['mass_lo'],row['mass_hi'])
    return T,w,m
def truncate(data):
    T,w,m=law(data)
    D=10**68
    J=range(684,1259)
    edge=1258
    coeff=[0]*(2*edge+1)
    for j,y,t in zip(J,w,T):
        coeff[edge+j]=coeff[edge-j]=floor_scaled(y/(2*t.cosh()),D)
    W=P(coeff)
    f=P([floor_scaled(A(-4).exp(),D)])
    n=43
    R=n*edge
    arr=[0]*(2*R+1)
    rem=tot=Q(1,D)
    arr[R]=int(f[0])
    for k in range(1,n+1):
        f=(4*(W*f))//(D*k)
        assert f.length()<=2*k*edge+1
        vec=f.coeffs()+[0]*(2*k*edge+1-f.length())
        assert vec==vec[::-1] and min(vec)>=0 and sum(vec)<=D
        for j,p in enumerate(vec):
            arr[R-k*edge+j]+=int(p)
        rem=Q(4,k)*(rem+Q(1150,D))+Q(len(vec),D)
        tot+=rem
    assert sum(arr)<=D
    # The input mass of this tilted Poisson law is <= 1.
    pk=A(-4).exp()
    for j in range(1,n+2):
        pk*=A(4)/j
    tail=pk/(1-A(4)/(n+2))
    err=a(tot)+tail
    assert err<a('1e-29')
    v=(-A(1)/1024).exp()
    bound=A(0).union(err)
    left=[]
    cur=A(0)
    for s in arr[:R+3073]:
        cur=cur*v+s
        left.append(cur)
    c=[]
    for j in range(3073):
        c.append((left[R+j]+left[R-j]-arr[R+j])/D+bound)
    B=c[0]
    # right-hand recursion equals left at the reflected index by symmetry
    mu=a('0.0243909023982')
    g=[]
    minimum=mu*(6*A(3).tanh()-m)
    for j,row in enumerate(data):
        t=A(j)/1024
        y=c[j]/t.cosh()
        check(y,row['gradient_lo'],row['gradient_hi'])
        g.append(y)
        minimum=minimum.min(y+mu*(2*t*t.tanh()-m))
    delta=mu*(A(4)/1024).exp()/(2*1024**2)
    lower=B-4*(sum(q*g[j] for q,j in zip(w,J))-minimum+delta)
    return B,lower,err,tot

def main():
    B,lower,err,tot=truncate(table('lattice'))
    with open('continuum.json',encoding='utf8') as f:
        runs=json.load(f)
    assert [k['N'] for k in runs]==[98304,131072]
    for res in runs:
        check(B,*res['B_feasible'])
        check(lower,*res['B_lower'])
        assert a(res['error_percent'][0])<50*lower<50*B<a(res['error_percent'][1])
    def box(z):
        return [str(z.lower().fmpq()),str(z.upper().fmpq())]
    saved=dict(precision=ctx.prec,scale_exponent=68,cutoff=43,rounding_bound=str(tot),
               total_bound=str(err.upper().fmpq()),overlap=box(B),tangent_floor=box(lower),
               verified_grid_values=3073)
    with open('convolution.json','w',encoding='utf8',newline='\n') as f:
        json.dump(saved,f,indent=1)
        f.write('\n')
    print('Integer convolution',B.str(26),lower.str(26),err.str(6))
if __name__=='__main__':
    main()
