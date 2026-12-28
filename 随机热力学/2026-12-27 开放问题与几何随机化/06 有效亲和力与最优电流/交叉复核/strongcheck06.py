"""High-precision tests for both signs and the split-affinity refinement."""
import sys
sys.dont_write_bytecode=True
import mpmath as mp
from verify06 import sample,check,edge_maps
import numpy as np
from scipy.optimize import brentq
from pathlib import Path
import json

def envelope(d,e,L,eta,steps=240):
    d,e=map(mp.mpf,(d,e))
    A=1/mp.expm1(d)
    C=1+A
    V=C+A
    if e:
        Av=1/mp.expm1(e)
        Cv=1+Av
        Vv=Av+Cv
    def terms(s):
        T=V-2*eta*s
        if e:
            c=V**2+2*V*Vv+1
            alpha=(T*(V+Vv)+mp.sqrt((Vv*Vv-1)*T*T+c))/c
        else:
            alpha=T/V
        x=(C-s)/A if eta>0 else (A+s)/C
        y=(C-eta*s)*(A-eta*s)/(A*C*alpha**2)
        return -eta*(mp.log(y)+L*mp.log(x)),alpha,x
    lo=mp.mpf(0)
    hi=min(mp.mpf(1),A) if eta>0 else mp.mpf(1)
    for _ in range(steps):
        md=(lo+hi)/2
        if terms(md)[0]>0: hi=md
        else: lo=md
    s=(lo+hi)/2
    deriv,al,x=terms(s)
    if steps>=220:
        check(abs(deriv)<mp.mpf("1e-34"),("derivative",deriv,s))
    u=A if eta>0 else C
    D=lambda x,y:x*mp.log(x/y)-x+y
    K=0
    if e:
        t=(mp.sqrt(1+4*al**2*Av*Cv)-1)/2
        K=D(1+t,al*Av)+D(t,al*Cv)-e
    H=d+e+K+D(C-eta*s,al*C)+D(A-eta*s,al*A)+L*D(x*u,u)
    check(H>=d+e-mp.mpf("1e-25"),("minimum",d,e,L,eta,H))
    if eta<0:
        check(H<d+e+d+mp.mpf("1e-22"),("negative ceiling",d,e,L,eta,H))
    r=dict(H=H,x=x,s=s,alpha=al)
    if e:
        chi=(C-eta*s)*x**(L if eta>0 else 0)/(al*A)
        b=mp.log(chi*(1+t)/(al*Av))
        if steps>=220:
            check(abs(b-L*u*(x-1)-H)<mp.mpf("1e-31"),("sharpness",H,b,x))
        r.update(b=b)
    return r

def actual(d,e,L,eta,eps,data):
    R,E=mp.exp(d),mp.exp(e)
    r=R*E
    M=E*(R-1)/(E-1)
    n=L+3
    W=mp.matrix(n)
    delta=eps**5
    def link(i,j,k):
        W[i,j]=k
        W[j,i]=delta
    if eta>0:
        link(1,2,r)
        link(2,0,1)
        link(0,3,1)
        end=1
    else:
        link(0,2,1)
        link(2,1,1)
        link(1,3,r)
        end=0
    for i in range(3,n):
        link(i,i+1 if i+1<n else end,eps)
    V=[sum(W[i,j] for j in range(n)) for i in range(n)]
    Z=W[2:,2:]-mp.diag(V[2:])
    G=(-Z)**-1
    U=W[:2,2:]*G*W[2:,:2]
    T=W[:2,2:]*G*G*W[2:,:2]
    check(eta*(T[0,1]/U[0,1]-T[1,0]/U[1,0])>0,"prescribed sign")
    p=M*U[0,1]
    q=M*U[1,0]/r
    ratio=(q+U[1,0])/(p+U[0,1])
    occ=mp.matrix([[ratio,1]])*W[:2,2:]*G
    j=(ratio*p-q)/(1+ratio+sum(occ))
    em=mp.log(ratio*p/q)
    dm=mp.log(U[1,0]/(U[0,1]*ratio))
    check(abs(dm-d)+abs(em-e)<mp.mpf("1e-60"),"fixed two measured fluxes")
    b=data["b"]
    def determinant(theta):
        U=W[:2,2:]*(mp.eye(n-2)*theta-Z)**-1*W[2:,:2]
        return ((theta+p+V[0]-U[0,0])*(theta+q+V[1]-U[1,1])
               -(p*mp.exp(-b)+U[0,1])*(q*mp.exp(b)+U[1,0]))
    x=data["x"]
    x0=eps*(x-1)
    x1=x0+eps*min(x,abs(x-1))*mp.mpf(".000001")
    theta=mp.findroot(determinant,(x0,x1),tol=mp.mpf("1e-77"),verify=False,maxsteps=45)
    err=abs(determinant(theta))
    check(err<mp.mpf("1e-48") and eta*theta>0,("root",err,eta,theta))
    inner=(mp.eye(n-2)*theta-Z)**-1
    check(min(inner)>=0,"resolvent signs")
    lower=b-theta/j
    gap=data["H"]-lower
    check(gap>=-mp.mpf("1e-36"),("index",eta,d,e,L,eps,gap))
    return dict(d=float(d),e=float(e),L=L,sign=eta,eps=float(eps),j=float(j),theta=float(theta),
                predicted=mp.nstr(data["H"],26),achieved=mp.nstr(lower,26),
                gap=float(gap),residual=float(err))

def high_precision():
    mp.mp.dps=105
    runs=[]
    for ds,es in [("0.02","0.1"),("0.9","1.1"),("4","0.0001"),("6","3")]:
        d,e=map(mp.mpf,(ds,es))
        for L in (1,3,6):
            for eta in (1,-1):
                opt=envelope(d,e,L,eta)
                prev=None
                for eps in map(mp.mpf,["1e-6","1e-12","1e-20"]):
                    entry=actual(d,e,L,eta,eps,opt)
                    check(prev is None or entry["gap"]<prev,("rates",prev,entry))
                    runs.append(entry)
                    prev=entry["gap"]
    print("reciprocal tests",len(runs),"max final gap",max(x["gap"] for x in runs if x["eps"]<1e-18),flush=True)
    return runs

def scan():
    mp.mp.dps=45
    cases=sample(True)
    count=0
    errs=[]
    for row in cases:
        if row["L"]==0 or abs(row["dmu"])<1e-9: continue
        a=mp.mpf(row["a"]);e=mp.mpf(row["e"])
        d=a-e
        eta=1 if row['dmu']>0 else -1
        L=row['L']
        tight=envelope(d,e,L,eta,100)["H"]
        eta_bound=envelope(a,0,L,eta,100)["H"]
        check(tight<=eta_bound+1.e-12,("split monotonicity",d,e,L,eta))
        check(row["H"]<=row["j"]*tight+1.e-9,("observations",row,tight))
        errs.append(float(row["H"]-row["j"]*tight))
        count+=1
    print("random split-sign cases",count,"largest signed deviation",max(errs))
    return dict(cases=count,max_signed_violation=max(errs))
def interpolate():
    d,e=1.1,.7
    R,E=np.exp(d),np.exp(e)
    r=R*E
    M=E*(R-1)/(E-1)
    eps=.001
    delta=eps**3
    targets=[]
    for eta in (-1,1):
        for L in (1,3):
            n=3+L
            W=np.zeros((n,n))
            def link(i,j,k):
                W[i,j],W[j,i]=k,delta
            start=0 if eta>0 else 1
            end=1-start
            link(end,2,r if eta>0 else 1)
            link(2,start,1)
            link(start,3,1 if eta>0 else r)
            for i in range(3,n): link(i,i+1 if i+1<n else end,eps)
            Z=np.diag(W.sum(1)[2:])-W[2:,2:]
            G=np.linalg.inv(Z)
            U=W[:2,2:]@G@W[2:,:2]
            W[0,1],W[1,0]=M*U[0,1],M*U[1,0]/r
            scale=np.trace(G[1:,1:])/G[0,0]
            def model(t):
                V=W.copy()
                V[3:]*=scale**t
                result=edge_maps(V)
                check(abs(result["a"]-d-e)<1e-7 and abs(result["e"]-e)<1e-7,
                      ("data mismatch",eta,t,result))
                return result
            upper=float(envelope(d,e,L,eta,100)["H"])
            low=model(1.)
            high=model(0.)
            check(abs(low["H_over_j"]-d-e)<1.e-7,("equalized",low))
            for frac in (.2,.5,.8):
                target=d+e+frac*(upper-d-e)
                check(high["H_over_j"]>target,("starting point",high,target))
                t=brentq(lambda z:model(z)["H_over_j"]-target,0.,1.,xtol=1.e-10)
                out=model(t)
                check(abs(out["H_over_j"]-target)<1.e-7 and eta*out["dmu"]>0,
                      ("interval",t,target,out))
                targets.append(dict(eta=eta,L=L,d=d,e=e,fraction=frac,target=target,
                                    H_over_j=out["H_over_j"],measured_e=out["e"],clock=1/out["j"],
                                    factor=scale**t))
    print("interior targets",len(targets),max(abs(o["target"]-o["H_over_j"]) for o in targets))
    return targets

if __name__=="__main__":
    report={"fixed":high_precision(),"random":scan(),"interior":interpolate()}
    mp.mp.dps=90
    report["table"]=[dict(d=d,e=e,L=L,
        plus=float(envelope(d,e,L,1,225)["H"]/(d+e)),
        minus=float(envelope(d,e,L,-1,225)["H"]/(d+e)))
        for d,e in ((.5,1.5),(1.5,.5)) for L in (1,4,16,64)]
    Path("strong06.json").write_text(json.dumps(report,indent=2,allow_nan=False),encoding="utf-8")
