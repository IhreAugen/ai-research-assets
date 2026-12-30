"""A tail bound at the Burnside (Bolza) period matrix in Pioline, Eq. (77).
Cor. 2 of arXiv:1504.04182, restricted to rho=sigma=-1/2+i/sqrt(2), v=1/2.
No reported decimal for the invariant is used as an input to the calculation.
"""
from tables import Ball as A, Q, emit, pair, sandwich, record
from math import isqrt
pi=A.pi()
def coeffs(n):
    # Six-coloured partitions via the logarithmic derivative of their series.
    N=(n*n+1)//4
    sigma=[0]*(N+1)
    for d in range(1,N+1):
        for i in range(d,N+1,d):
            sigma[i]+=d
    part=[1]
    for i in range(1,N+1):
        v=6*sum(sigma[d]*part[i-d] for d in range(1,i+1))
        assert v%i==0
        part.append(v//i)
    co={}
    for m in range(-1,n*n+1):
        co[m]=sum((1 if j%2 else -1)*(1 if j==0 else 2)*part[(m+1-j*j)//4]
                  for j in range(isqrt(m+1)+1) if (m+1-j*j)%4==0)
    assert [co[j] for j in (-1,0,3,4,7)]==[-1,2,-8,12,-39]
    return co

def tail(n):
    # m<=n², c(m)<= e^(pi*n+pi/2/n) (1+sqrt(2n)), n>=1.
    # <= 3n exp(pi(n+1/(2n))). |Li_j|<=2q. See the analytic estimate in S.
    x=(pi*(1-A(2).sqrt())).exp()
    if n<6:
        return 4096*sum(j**6*x**j for j in range(n+1,7))+tail(6)
    ratio=x*(A(n+2)/(n+1))**6
    assert ratio<1
    return 4096*(n+1)**6*x**(n+1)/(1-ratio)

def bolza(N):
    co=coeffs(N)
    z=A(3).zeta()
    det=Q(1,2)
    # n=0 means k=l=0 and b=1. Li_1(-1)=-log 2, Li_3(-1)=-3 zeta(3)/4.
    v=pi*A(2).sqrt()/6+5*z/(4*pi*pi*det)
    v+=15*z/(16*pi*pi*det)-A(2).log()
    shells=[]
    for n in range(1,N+1):
        g=pi*A(2).sqrt()*n
        q=(-g).exp()
        c=[0,0]
        mc=[0,0]
        terms=0
        for k in range(n+1):
            h=4*k*(n-k)
            B=isqrt(h+1)
            for b in range(0,B+1):
                m=h-b*b
                i=(n+b)%2
                mult=2 if b else 1
                c[i]+=mult*co[m]
                mc[i]+=mult*m*co[m]
                terms+=mult
        incr=A(0)
        for i in (0,1):
            x=(-1)**i*q
            incr+=5*c[i]*(x.polylog(3)+g*x.polylog(2))/(4*pi*pi*det)-mc[i]*(1-x).log()
        v+=incr
        shells.append({'n':n,'terms':terms,'even_c':c[0],'odd_c':c[1],
            'even_mc':mc[0],'odd_mc':mc[1], **pair('partial',v,33),
            **pair('tail_bound',tail(n),40)})
    R=tail(N)
    assert R<Q(1,10**34)
    emit('shells',shells)
    floor=1/(96*pi)
    ceiling=(v+R)/(48*pi)
    assert floor<ceiling
    meta={'max_total_index':N,'terms':1+sum(s['terms'] for s in shells),
          'tail_less_than':'1e-34',**sandwich('bolza_phi',v-R,v+R,31),
          **pair('global_quartic_strict_floor',floor,24),
          **pair('global_quartic_ceiling',ceiling,24),
          **pair('relative_width_percent',100*(ceiling/floor-1),12)}
    record('bolza',meta)
    print(meta)

if __name__=='__main__':
    bolza(96)
