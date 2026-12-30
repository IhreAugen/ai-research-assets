"""Read Pioline's box cutoff literally. Direct k,l,b enumeration.
Coefficients from a product, independent of the divisor-sum recurrence.
"""
import json
from math import isqrt,comb
from tables import BASE, Ball as A, Q, emit, record, pair
def colored(top):
    a=[0]*(top+1)
    a[0]=1
    for i in range(1,top+1):
        for j in range(top,i-1,-1):
            a[j]+=sum(comb(5+r,5)*a[j-i*r] for r in range(1,1+j//i))
    c={}
    for t in range(top+1):
        c[4*t]=2*sum(a[t-j*(j+1)] for j in range(1+isqrt(t)) if j*(j+1)<=t)
        c[4*t-1]=-a[t]-2*sum(a[t-j*j] for j in range(1,1+isqrt(t)))
    return c
def recompute(L):
    c=colored(L**2)
    z=A(3).zeta()
    pi=A.pi()
    result=(pi/(3*A(2).sqrt())+35*z/(8*pi**2)-A(2).log())
    shells=[A(0) for j in range(L+1)]
    log_terms={}
    for k in range(L+1):
        for l in range(L+1):
            if k+l==0:
                continue
            for b in range(-L,L+1):
                d=4*k*l-b*b
                if d<-1:
                    continue
                h=max(k,l,abs(b))
                sign=1 if (b-k-l)%2==0 else -1
                if (k+l,sign) not in log_terms:
                    t=pi*(k+l)*A(2).sqrt()
                    w=sign*(-t).exp()
                    # Independent finite series + absolute error term.
                    def li(a,top=72):
                        x=sum(w**j/(j**a) for j in range(1,top+1))
                        return x+A(0,2*abs(w)**(top+1))
                    log_terms[k+l,sign]=li(1),5*(li(3)+t*li(2))/(2*pi**2)
                log,poly=log_terms[k+l,sign]
                shells[h]+=c[d]*(d*log+poly)
    return [result+sum(shells[:l+1]) for l in range(1,L+1)]

if __name__=="__main__":
    vals=recompute(24)
    b=json.loads((BASE/"bolza.json").read_text())
    target=A(b["bolza_phi_lo"]).union(A(b["bolza_phi_hi"]))
    quoted=A("0.51986038541995901150")
    out=[]
    for n,x in enumerate(vals,1):
        out.append({'max_index':n,**pair('box',x,28),**pair('box_minus_full',x-target,27)})
    assert abs(vals[14]-target)<Q(5,10**21)
    assert abs(vals[-1]-target)<Q(2,10**31)
    assert Q(2943,10**20)<quoted-target<Q(2944,10**20)
    emit("boxes",out)
    print("box-15",vals[14].str(27),"quote minus box",(quoted-vals[14]).str(8),
          "quote minus full",(quoted-target).str(9))
    print("box-24",(vals[-1]-target).str(8))
