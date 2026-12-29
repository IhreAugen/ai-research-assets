"""Certified witnesses with three nested intervals of elevated residence.

Cauchy-weighted tilt is integrated by the winding bound. Sign-changing
roots of disjoint intervals give positive contributions individually.
Dropping every uncounted eigenvalue is safe for a lower witness.
"""
from pathlib import Path
import csv
import json
import numpy as np
from flint import arb as A, ctx
from certify import signed, floor_at, text

BASE=Path(__file__).resolve().parent
# z in hundredths, half-widths and mixture weights in thousandths, half grid
DATA={1:(226,[24,88,320],[655,269,76],10),
      2:(527,[153,422,1009],[448,366,186],5),
      4:(2345,[154,426,1099],[274,440,286],2),
      6:(7267,[109,334,1039],[281,512,207],2)}

def profile(a):
    length,width,num,n=DATA[a]
    assert sum(num)==1000 and 0<min(width) and 2*max(width)<10*length
    z=A(length)/100
    w=[A(x)/1000 for x in width]
    p=[A(x)/1000 for x in num]
    def cross(U,V):
        u,v=max(U,V),min(U,V)
        return z/(4*u*v)*(2*v-(z-2*u).sinh()*(2*v).sinh()/z.sinh())-1
    C=sum(p[i]*p[j]*cross(w[i],w[j]) for i in range(3) for j in range(3))
    assert C>1
    k=1/C.sqrt()
    d=[w[0],w[1]-w[0],w[2]-w[1],z/2-w[2]]
    r=[1-k+k*sum(p[i]*z/(2*w[i]) for i in range(j,3)) for j in range(4)]
    assert min(d)>0 and min(r)>0 and (sum(h*y for h,y in zip(d,r))*2-z).contains(0)
    return z,d,r,k,C,n

def discr(y,d,r):
    """Real transfer matrix on a half cell, reflected to get the trace."""
    P,Q,R,S=A(1),A(0),A(0),A(1)
    for dx,rho in zip(d,r):
        h=1-rho*y
        if h>0:
            t=h.sqrt()
            c=(t*dx).cosh()
            s=(t*dx).sinh()/t
        elif h<0:
            t=(-h).sqrt()
            st,c=(t*dx).sin_cos()
            s=st/t
        else:
            # Entire extensions near h=0.
            assert abs(h)*dx*dx<A('1e-30')
            err=A('0 +/- 1e-28')
            c=1+err
            s=dx*c
        P,Q,R,S=c*P+s*R,c*Q+s*S,h*s*P+c*R,h*s*Q+c*S
    return P*S+Q*R

def locate(a,d,r,n):
    """Floating signs only propose brackets. All are verified in Arb."""
    x=np.linspace(0,34/a,20001)
    P,S=np.ones_like(x),np.ones_like(x)
    Q,R=np.zeros_like(x),np.zeros_like(x)
    for dx,rho in zip(map(float,d),map(float,r)):
        h=1-rho*x
        t=np.sqrt(abs(h))*dx
        c=np.where(h<0,np.cos(t),np.cosh(t))
        s=np.where(h<0,np.sin(t),np.sinh(t))/np.where(t==0,1,t)*dx
        s=np.where(t==0,dx,s)
        P,Q,R,S=c*P+s*R,c*Q+s*S,h*s*P+c*R,h*s*Q+c*S
    f=P*S+Q*R
    for j in range(n+1):
        c=(A(j)/n).cos_pi()
        g=f-float(c)
        pos=np.flatnonzero(g[:-1]*g[1:]<0)
        yield j,c,[(A(int(i)*34)/(20000*a),A((int(i)+1)*34)/(20000*a))
                       for i in pos]

def isolate(d,r,c,l,h):
    F=lambda x:discr(x,d,r)-c
    s=1 if F(h)>0 else -1
    assert s*F(h)>0 and s*F(l)<0
    for _ in range(59):
        mid=((l+h)/2).mid()
        test=s*F(mid)
        if test>0: h=mid
        else:
            assert test<0
            l=mid
    assert s*F(l)<0 and s*F(h)>0
    return l,h,s

def run():
    ctx.prec=224
    out={}
    with (BASE/'brackets.csv').open('w',encoding='utf8',newline='') as f:
        log=csv.writer(f,lineterminator='\n')
        log.writerow(['a','j','n','index','lo_numerator','hi_numerator','denominator','right_sign','term'])
        for a in DATA:
            z,d,r,k,C,n=profile(a)
            trace=A(0)
            nr=0
            for j,c,segments in locate(a,d,r,n):
                prev=A(0)
                value=A(0)
                for index,(l,h) in enumerate(segments):
                    u,v,s=isolate(d,r,c,l,h)
                    y=u.union(v)
                    # Store checkable rational brackets, including the sign.
                    den=10**22
                    left=int((u*den).floor().unique_fmpz())
                    right=int((v*den).ceil().unique_fmpz())
                    L,H=A(left)/den,A(right)/den
                    assert L>prev and s*(discr(L,d,r)-c)<0 and s*(discr(H,d,r)-c)>0
                    prev=H
                    t=2*(-a*y).exp()/(z*y)
                    log.writerow([a,j,n,index,left,right,den,s,text(t)])
                    value+=t
                assert value>0
                nr+=len(segments)
                trace+=value*(1 if j not in (0,n) else A(1)/2)/n
            alias=2/((2*n*z).exp()-1)
            step=trace-alias
            # Convolve the probability density on each interval with a
            # normalized C-infinity bump. Retune to k_e so that M=2 exactly.
            eps=A(1)/10**7
            assert C-4*z*eps>1
            k_max=1/(C-4*z*eps).sqrt()
            smooth_loss=z*k*k*eps*27/A(1).exp()**3/a
            witness=step-smooth_loss
            print(a,nr,signed(floor_at(step)),signed(floor_at(witness)),flush=True)
            out[a]=dict(parameters=DATA[a],z=text(z),segments=[text(x) for x in d],
                        r=[text(x) for x in r],C=text(C),k=text(k),root_count=nr,
                        partial=text(trace),alias=text(alias),step_lower=signed(floor_at(step)),
                        support_radius=text(eps),new_weight_cap=text(k_max),loss_cap=text(smooth_loss),
                        smooth_lower=signed(floor_at(witness)))
    (BASE/'layers.json').write_text(json.dumps(dict(M=2,precision=ctx.prec,
        convention='B is twice Bayes error',records=out),indent=2)+'\n',encoding='utf8',newline='\n')
if __name__=='__main__':
    run()
