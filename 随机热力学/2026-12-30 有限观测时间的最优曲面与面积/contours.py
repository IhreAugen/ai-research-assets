"""Direct checks of the finite difference formula. No inference from a discrete optimum."""
from pathlib import Path
import csv
import math
import numpy as np
from scipy.linalg import eigh
from scipy.special import roots_legendre
from scipy.optimize import root

BASE=Path(__file__).resolve().parent
def emit(name,rows):
    keys=list(rows[0])
    with (BASE/name).open("w",encoding="utf8",newline="") as f:
        out=csv.DictWriter(f,keys,lineterminator="\n")
        out.writeheader()
        out.writerows(rows)

def network(m):
    j=np.arange(m)
    dif=np.eye(m)-np.roll(np.eye(m),1,axis=0)
    weight=1+((j*j+7*j+3)%11)/6
    A=(dif.T*weight)@dif
    # Scramble the angles by a deterministic permutation.
    order=np.argsort((j*j+3*j)%m,kind="stable")
    a=order*2*np.pi/m
    W=np.column_stack([np.ones(m),np.cos(a)/np.sqrt(3),np.sin(a)/np.sqrt(3)])
    return A,W

def filters(x):
    sm=x<.1
    y=np.where(sm,1.,x)
    q=-np.expm1(-y)/y
    h=2*(1-q)/y
    u=(q-np.exp(-y))/y
    a=x[sm]
    def series(c):
        return np.polynomial.polynomial.polyval(-a,[c(k)/math.factorial(k) for k in range(13)])
    q[sm]=series(lambda k:1/(1+k))
    h[sm]=series(lambda k:2/(1+k)/(2+k))
    u[sm]=series(lambda k:1/(2+k))
    return q,h,u

def spectral(A,W,r,T):
    n=len(r)
    l,v=eigh(A,np.diag(r))
    assert abs(l[0])<3.e-8 and min(l[1:])>0
    l[0]=0
    x=l*T
    q,h,u=filters(x)
    d=x[None,:]-x[:,None]
    ok=abs(d)>2.e-6*(1+np.maximum.outer(x,x))
    k=(q[:,None]-q[None,:])/np.where(ok,d,1)
    # For coalescing eigenvalues use the diagonal limit at the midpoint.
    k[~ok]=filters(np.add.outer(x,x)[~ok]*.5)[2]
    b=v.T@W
    value=h[1:]@np.sum(b[1:]*b[1:],axis=1)/n
    gradient=-np.sum((v@(k*(b@b.T)))*v,axis=1)
    return value,gradient

def quadrature(n):
    x,w=roots_legendre(n)
    d=np.exp(3j*np.pi/4)
    for t,v in zip(x,w):
        z=np.exp(3j*np.pi/4*t)
        yield z,v*.375*z
        r=1+45*(1+t)
        for sign,ray in ((1,d),(-1,d.conjugate())):
            yield r*ray,sign*45*v*ray/(2j*np.pi)

def contour(A,W,rho,r,T,n,long):
    # Long form differentiated with moving source, short form with fixed source.
    m=len(r)
    e=np.zeros(W.shape[1])
    e[0]=1.
    v0=W-rho[:,None]*e if long else W
    dist=r-rho
    out=np.zeros(4,dtype=complex)
    for w,dw in quadrature(n):
        z=w/T
        if long:
            q=z
            l=A
            pref=np.exp(w)*dw/w**2
        else:
            q=1
            l=A/z
            pref=np.exp(w)*dw/w**3
        v=np.linalg.solve(l+q*np.diag(rho),v0)
        c=(e if long else 0)+q*v
        h=dist[:,None]*c
        grad=-q*np.sum(v*v,axis=1)-(2*v[:,0] if long else 0)
        another=np.linalg.solve(l+q*np.diag(r),h)
        b=e if long else W/rho[:,None]
        h0=dist[:,None]*b
        main=np.linalg.solve(l+q*np.diag(r),h0)
        out+=pref*np.array([np.sum(v0*v),grad@dist,np.sum(h*another),np.sum(h0*main)])/m
    assert np.max(abs(out.imag))<1.e-10
    return out.real

def solve(A,W,T):
    n=len(W)
    def objective(vec):
        r=1+np.r_[vec,-sum(vec)]
        y,g=spectral(A,W,r,T)
        return g[:-1]-g[-1]
    sol=root(objective,np.zeros(n-1),tol=3.e-11)
    assert max(abs(objective(sol.x)))<2.e-12
    return 1+np.r_[sol.x,-sum(sol.x)]

def asymptotic(A,W):
    n=len(W)
    G=W[:,1:]
    U=np.linalg.solve(A+np.ones_like(A)/n,G)
    h=np.sum(U*U,axis=1)
    short=-np.sum((A@W)*W,axis=1)/4
    short-=short.mean()
    hlong=A@h/2
    return short,hlong,np.mean(short**2)*4/3,(h@(A@h))/(2*n)

def trial(n):
    k=np.arange(n)
    for i,v in enumerate([1+.12*np.sin(k**2),2.**(-(k%6)),1+99*(k==0),
                         1+9999*(k==n-1),1+299*(k%3==0)]):
        yield i,v/v.mean()

def main():
    graphs=[]
    slopes=[]
    rows=[]
    for n in (5,7,9):
        A,W=network(n)
        s,h,gs,gl=asymptotic(A,W)
        for i in range(n):
            graphs.append(dict(n=n,site=i,edge_to_prev=-A[i,i-1],gx=W[i,1],gy=W[i,2],
                               short=s[i],long=h[i]))
        for T in [2.**k for k in range(-12,13)]:
            rho=solve(A,W,T)
            base=spectral(A,W,np.ones(n),T)[0]
            y,grad=spectral(A,W,rho,T)
            side="long" if T>=1 else "short"
            profile=(rho-1)*T if T>=1 else (rho-1)/T
            diff=profile-(h if T>=1 else s)
            ratio=(base-y)*T**3/gl if T>=1 else (base-y)/T**2/gs
            slopes.append(dict(n=n,T=T,side=side,canonical=base,candidate=y,
                               slope=gl if T>=1 else gs,ratio=ratio,
                               min_r=min(rho),max_r=max(rho),span=np.ptp(grad),
                               profile_error=max(abs(diff))))
            assert min(rho)>0 and np.ptp(grad)<4.e-12
            if T<=2.**-12 or T>=2.**10:
                assert max(abs(diff))<.003 and abs(ratio-1)<.02
        for T in (1/64,1/4,1,4,64):
            # Nonstationary reference keeps the linear term observable.
            rho=1+.05*np.cos(np.arange(n)*2*np.pi/n)
            val,g=spectral(A,W,rho,T)
            for case,r in trial(n):
                alt=spectral(A,W,r,T)[0]
                for long in (False,True):
                    v,d,b,b0=contour(A,W,rho,r,T,128,long)
                    scale=T if long else 1
                    offset=0 if long else 1
                    direct=(alt+offset)*scale/2
                    vv=(val+offset)*scale/2
                    dd=g@(r-rho)*scale/n
                    err=max(abs(v-vv),abs(d-dd),abs(v+d+b-direct))
                    assert b0>0 and err<5.e-9
                    rows.append(dict(n=n,T=T,case=case,form="centered" if long else "fixed",
                            contrast=max(r)/min(r),base=vv,derivative=dd,trial=direct,
                            contour_base=v,contour_derivative=d,remainder=b,principal=b0,
                            relative_correction=(b-b0)/b0,error=err))
    for name,t in [("models",graphs),("response",slopes),("contours",rows)]:
        emit(name+".csv",t)
    print("cross checks",len(rows),max(r["error"] for r in rows))
    print("slope checks",len(slopes),max(r["span"] for r in slopes))

if __name__=="__main__":main()
