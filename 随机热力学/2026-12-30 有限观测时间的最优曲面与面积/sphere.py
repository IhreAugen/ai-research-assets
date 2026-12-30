"""Independent diagnostics on the sphere. All entries here are approximations.
Uses the chamber coordinates and parity of item 07, with a different basis evaluation.
"""
import os
for name in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[name]="1"
import csv
from pathlib import Path
from math import pi,log,sqrt,asinh
import numpy as np
from scipy.linalg import eigh
from scipy.special import roots_legendre, sph_harm_y
from flint import arb
from contours import emit
from witness import witness
BASE=Path(__file__).resolve().parent
H=asinh(1)/(12*sqrt(2)*pi)

def chamber(q):
    x,w=roots_legendre(q)
    s,t=(v.ravel() for v in np.meshgrid((1+x)/2,(1+x)/2))
    weight=np.outer(w,w).ravel()/4
    d=1/np.sqrt((1+t*t)*(1+s*s)*(1+s*s*t*t))
    a=np.array([np.ones_like(s),s,s*t])
    a/=np.linalg.norm(a,axis=0)
    Z=48*sum(weight*d)
    beta=np.tile(weight*d,3)*16/Z
    X,Y,z=np.hstack([a[[1,2,0]],a[[0,2,1]],a])
    omega=np.tile(16*weight*s*a[0]**3,3)
    assert abs(sum(beta)-1)<1.e-12 and abs(sum(omega)-4*pi)<1.e-11
    return z,np.arctan2(Y,X),beta,omega,Z

def log_check(q):
    z,phi,b,o,Z=chamber(q)
    # Resolve the integrable log(s) endpoint by the substitution s=y^6.
    x,w=roots_legendre(q)
    y,t=(v.ravel() for v in np.meshgrid((1+x)/2,(1+x)/2))
    s=y**6
    weight=np.outer(w,w).ravel()/4*6*y**5
    d=1/np.sqrt((1+t*t)*(1+s*s)*(1+s*s*t*t))
    u=np.sqrt(1+s*s*(1+t*t))
    # log|x|=log(tan(theta/2)), stable near the north pole.
    L=6*np.log(y)+np.log1p(t*t)/2-np.log1p(u)
    f=L/u-s/u*np.arctanh(s/u)-s*t/u*np.arctanh(s*t/u)
    h=-16/(12*pi*Z)*(weight*d)@f
    return dict(q=q,Z=Z,branch=h,error=abs(h-H),K2=b@((o/b)**2))

def expansion(L,q):
    z,phi,w,omega,Z=chamber(q)
    theta=np.arccos(z)
    vec=[]
    pole=[]
    diag=[]
    for l in range(1,L+1,2):
        for m in range(0,l+1,4):
            vec.append(sph_harm_y(l,m,theta,phi).real*(1 if not m else sqrt(2)))
            pole.append(sqrt((2*l+1)/(4*pi)) if not m else 0)
            diag.append(l*(l+1))
    vec=np.array(vec)
    gram=(vec*omega)@vec.T
    gram_err=np.max(np.abs(gram-np.eye(len(vec))))
    assert gram_err<2.e-10
    # Three extra functions z*r3, z*(r1+r2), z*r1*r2*r3.
    # Cross stiffness from the spherical harmonic rows. The small
    # corner uses the explicit image of each new function on the surface.
    v=1-z*z
    s,t=np.cos(phi)**2*v,np.sin(phi)**2*v
    x,y,u=np.sqrt(1-s),np.sqrt(1-t),np.sqrt(v)
    R=x*y*u
    a=np.array([u,x+y,R])*z
    b=np.array([(6*v-1)*x*y,6*R*(x+y)-3*u*(x+y),
                11*v-13*v*v+(20*v-5)*s*t-1])*Z*z
    rhs=a@(b*w).T
    check=(a*omega)@vec.T
    gap=max(abs((b*w)@vec.T-check*diag).ravel())
    assert gap<1.e-9 and np.max(abs(rhs-rhs.T))<1.e-10
    cross=check*diag
    stiff=np.block([[np.diag(diag),cross.T],[cross,(rhs+rhs.T)/2]])
    aug=np.vstack([vec,a])
    bigger=(aug*w)@aug.T
    for k in (0,1,2,3):
        m=len(pole)+k
        # Work in stiffness norm. Projecting the new functions away
        # from the long harmonic list can cause near dependencies.
        rr=np.linalg.cholesky(stiff[:m,:m])
        v0=np.linalg.inv(rr)
        M=v0@bigger[:m,:m]@v0.T
        il,h=eigh((M+M.T)/2)
        lam=(1/il)[::-1]
        assert min(lam)>0
        v=(v0.T@h[:,::-1])*np.sqrt(lam)
        # z is the first column times sqrt(4 pi/3). Its inner products
        # are exactly the stiffness coefficients divided by lambda.
        # Using this identity avoids multiplication by a nearly singular mass matrix.
        weights=sqrt(4*pi/3)*(stiff[0,:m]@v)/lam
        c=(np.r_[pole,0.,2.,0.][:m]@v)*weights
        energy=weights@(weights/lam)
        V=weights@(weights/lam**2)
        branch=c@(1/lam)/3
        assert abs(sum(c)-1)<1.e-7 and abs(weights@weights-1/3)<1.e-9,(L,k,sum(c)-1,weights@weights-1/3)
        e=log(2)/(16*pi)
        assert energy<e+1.e-15,(L,k,e-energy)
        data=dict(L=L,q=q,extra=k,size=len(lam),first_rate=lam[0],gram=gram_err,
                  cross_error=gap,E=energy,E_missed=e-energy,V=V,
                  edge=branch,edge_missed=H-branch)
        yield data,lam,c

def values(T,lam,c):
    # Convolution of two exponential sums. Use a symmetric divided difference.
    q=lam*T
    z=np.exp(-q)
    den=np.abs(q[:,None]-q)
    phi=-np.expm1(-den)/np.where(den==0,1,den)
    phi[den==0]=1
    conv=T*c@((np.maximum.outer(z,z)*phi)@c)
    tail=c@(z/lam)
    b=c@z
    raw=(c@(1/lam)-tail-conv)/3
    corrected=H-(tail+conv)/3
    return b,raw/H,corrected/H

def test():
    checks=[]
    for q in (12,18,26,38,55,82):checks.append(log_check(q))
    emit("log_integral.csv",checks)
    assert checks[-1]["error"]<2.e-14
    modes=[]
    heat=[]
    with (BASE/"branch.csv").open(encoding="utf8") as f:bounds=list(csv.DictReader(f))
    for L,q in ((7,22),(15,32),(23,42),(31,52),(47,70),(63,88)):
        for data,lam,c in expansion(L,q):
            modes.append(data)
            for row in bounds:
                j=int(row["j"])
                if not -90<=j<=6:continue
                T=10**(j/30)
                b,g,alt=values(T,lam,c)
                low,hi=(float(arb(row[k])) for k in ("low_fraction","high_fraction"))
                distance=max(0,low-g,g-hi)
                distance_alt=max(0,low-alt,alt-hi)
                heat.append(dict(L=L,extra=data['extra'],j=j,T=T,b=b,raw=g,adjusted=alt,lo=low,hi=hi,
                             raw_miss=distance,adjusted_miss=distance_alt))
    emit("modes.csv",modes)
    emit("heat.csv",heat)
    for d in modes:
        x=[a for a in heat if a["L"]==d["L"] and a["extra"]==d["extra"]]
        print(d["L"],d["extra"],d["edge_missed"],max(a["raw_miss"] for a in x),
              max(a["adjusted_miss"] for a in x))
    assert modes[-1]["E_missed"]<1.e-5
    print(checks[-1])

def polynomial():
    # f_i and Euclidean partial derivatives in r. The cyclic order ends with i.
    terms=[]
    for i,j,k,n,d in witness():
        terms.append((i,j,k,n/d))
        if i!=j:terms.append((j,i,k,n/d))
    def calc(n,Z):
        r=np.sqrt([sum(n[j]**2 for j in range(3) if j!=i) for i in range(3)])
        k=-Z*np.prod(r)
        q=np.zeros(3)
        grad=np.zeros((3,3))
        p=r[None,:]**np.arange(13)[:,None]
        for i in range(3):
            a,b,c=(i+1)%3,(i+2)%3,i
            for d,e,f,g in terms:
                q[i]+=g*p[d,a]*p[e,b]*p[f,c]
                grad[i,a]+=g*d*p[d-1,a]*p[e,b]*p[f,c]
                grad[i,b]+=g*e*p[d,a]*p[e-1,b]*p[f,c]
                grad[i,c]+=g*f*p[d,a]*p[e,b]*p[f-1,c]
        u=n*q/Z
        if np.prod(r)==0:return k,(u@n)/3,u@u/3
        jac=(np.diag(q)-np.outer(n,n/r)*grad)/Z
        tang=jac@(np.eye(3)-np.outer(n,n))
        return k,(u@n+k*np.sum(tang*tang))/3,u@u/3
    return calc

def cut():
    Z=chamber(54)[-1]
    calc=polynomial()
    lines=[]
    for m in (0,1):
        top=np.arctan(sqrt(1+m))
        for i,t in enumerate(np.linspace(0,top,161)):
            n=np.array([np.sin(t)/sqrt(1+m),m*np.sin(t)/sqrt(1+m),np.cos(t)])
            k,late,h=calc(n,Z)
            early=(k+4*pi)/6
            lines.append(dict(ray=m,step=i,degrees=t*180/pi,curvature=k,short=early,
                      long=late,U2=h,short_normalized=early/(2*pi/3),long_normalized=late/H))
    assert abs(lines[0]["long"]-H)<1.e-12
    emit("profiles.csv",lines)

if __name__=="__main__":
    test()
    cut()
