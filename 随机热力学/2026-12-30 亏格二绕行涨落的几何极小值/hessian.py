"""Interval Hessian at the genus-two symmetric candidate in Siegel coordinates.
Uses the same Fourier expansion as bolza.py, with moment sums through degree 2.
Order of each real/imaginary block is rho,sigma,off-diagonal.
"""
from bolza import coeffs,pi
from tables import Ball as A, emit, pair, record, Q
from math import isqrt

def evaluate(N):
    co=coeffs(N)
    t=1/A(2).sqrt()
    p=2*pi
    u=5/(4*pi**2)
    f=1/t**2
    df=[-1/t**3,-1/t**3,A(0)]
    ddf=[[2/t**4,1/t**4,0],[1/t**4,2/t**4,0],[0,0,2/t**4]]
    grad=[pi/6,pi/6,-pi]
    real=[[A(0) for _ in range(3)] for _ in range(3)]
    imag=[[A(0) for _ in range(3)] for _ in range(3)]
    imag[2][2]=10*pi/(3*t)
    for i in range(3):
        grad[i]+=u*df[i]*A(3).zeta()
        for j in range(3):
            imag[i][j]+=u*ddf[i][j]*A(3).zeta()
    for n in range(0,N+1):
        C=[[[0,0] for _ in range(10)] for _ in range(2)]
        for k in range(n+1):
            l=n-k
            mmax=4*k*l
            lim=isqrt(mmax+1)
            for b in range(0 if n else 1,lim+1):
                m=mmax-b*b
                h=C[(n+b)%2]
                for idx,w in enumerate((1,l,k,b,l*l,l*k,l*b,k*k,k*b,b*b)):
                    if n and idx in (3,6,8):
                        continue
                    val=w*co[m]*(2 if n and b else 1)
                    h[idx][0]+=val
                    h[idx][1]+=val*m
        for s,mm in enumerate(C):
            if n==0 and s==0:
                continue
            L=p*t*n
            x=(-1)**s*(-L).exp()
            h=-(1-x).log()
            li0=x/(1-x)
            lim1=x/(1-x)**2
            g=x.polylog(3)+L*x.polylog(2)
            gL=-L*h
            gLL=-h+L*li0
            gXX=-h-L*li0
            for i in range(3):
                c,d=mm[1+i]
                grad[i]+=u*(df[i]*mm[0][0]*g+f*c*p*gL)-d*p*li0
                for j in range(3):
                    e,m=mm[[[4,5,6],[5,7,8],[6,8,9]][i][j]]
                    real[i][j]+=(u*f*gXX*e-lim1*m)*p*p
                    imag[i][j]+=u*(ddf[i][j]*g*mm[0][0]
                        +(df[i]*mm[1+j][0]+df[j]*c)*p*gL+f*e*p*p*gLL)+p*p*m*lim1
    # All first and second derivatives here are with respect to the unscaled coordinates.
    decay=(-pi*(A(2).sqrt()-1)).exp()
    ratio=decay*(A(N+2)/(N+1))**8
    assert ratio<1
    remainder=2**23*(N+1)**8*decay**(N+1)/(1-ratio)
    assert remainder<Q(1,10**28)
    err=A(0,remainder)
    return [x+err for x in grad],[[[x+err for x in r] for r in m] for m in (real,imag)]

def output():
    grad,blocks=evaluate(96)
    assert all(u.contains(0) for u in grad)
    rows=[]
    diag=[]
    for name,b in zip(('real','imag'),blocks):
        for i,r in enumerate(b):
            for j,x in enumerate(r):
                assert (x-b[j][i]).contains(0)
                rows.append({'block':name,'i':i,'j':j,**pair('derivative',x,24)})
            diag.append(r[i]-sum(abs(r[j]) for j in range(3) if i!=j))
    assert all(d>A(1)/5 for d in diag)
    emit("hessian",rows)
    record('critical',{'coordinates':['rho','sigma','off_diagonal'],
       'max_total_index':96,'mixed_block':'exactly zero by conjugation and translation',
       'criticality':'symmetry, independently checked for interval consistency',
       'gershgorin_lower_bound':'1/5','absolute_tail_per_entry':'<1e-28',
       'imaginary_gradient':[pair('value',g,28) for g in grad]})
    print("Two positive blocks, six interval margins above 1/5")
if __name__=="__main__":
    output()
