"""Independent simulations of response functions and checks of the matrix reductions."""
import os
for k in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[k]="1"
import sys
from fractions import Fraction as F
import json
import numpy as np
import scipy
from scipy.linalg import expm, eigvalsh
from scipy.integrate import quad_vec
from scipy.optimize import brentq, minimize_scalar
import exact
import finite
import negative
import identities
from exact import A0, Z0, ROOT, csvwrite, dump
from model import (sym,skew,low,inner,entropy,block,transfer,cut,experiment,one,complete,
                   optimize,normalized,full_value,full_solver,scalar_lower,scalar_target,
                   full_target,middle,threshold,robust)

SEED=7301821


def asmat(x):
    return np.array([[float(F(q)) for q in row] for row in x])


def exact_check(value,entry,tol=5e-13):
    a,b=map(float,entry["interval"])
    assert a-tol<value<b+tol


def stationary(A,P):
    D=sym(A@P)
    J=skew(A@P)
    v=np.trace(np.linalg.solve(P,J.T@np.linalg.solve(D,J)))
    assert abs(v-full_value(A,P))<1e-10
    return v


def curves(A,P,C,t):
    U=C@expm(-t*A)
    return U@P@C.T,U@sym(A@P)@C.T


def passive(report):
    A=asmat(report["A"])
    H=asmat(report["C"])
    orig=entropy(A)
    assert abs(orig-390/103)<1e-12
    success=[]
    data=[]
    for name,ids in [("passive",[2,3]),("first",[3]),("second",[2]),("both",[])]:
        row=report["rows"][name]
        P=asmat(row["P"])
        value=stationary(A,P)
        exact_check(value,row)
        if ids:
            optimum,hist=full_solver(A,ids)
            assert np.max(abs(P-optimum))<1e-10
            success.extend(dict(observation=name,step=j,value=z,gradient=g) for j,z,g in hist)
        Rmax=0
        for t in np.arange(0.,5.,1/16):
            c,u=curves(A,P,H,t)
            c0,u0=curves(A,np.eye(4),H,t)
            assert np.max(abs(c-c0))<1e-14
            for j in (0,1):
                if j+2 not in ids:
                    assert np.max(abs(u[:,j]-u0[:,j]))<1e-12
            Rmax=max(Rmax,np.max(abs(u-u0)))
            data.append(dict(record=name,t=t,**{f"C{i}{j}":c[i,j] for i in (0,1) for j in (0,1)},
                                       **{f"R{i}{j}":u[i,j] for i in (0,1) for j in (0,1)}))
        assert (Rmax<1e-13)==(not ids)
    csvwrite("newton_full",success)
    csvwrite("responses",data)
    # Optimize over an actual one-parameter family with a tilted probe.
    roots=np.roots([24408.,56525.,-9312.])
    angles=np.unique(np.r_[np.linspace(0,np.pi,301),np.mod(np.arctan(roots)+np.pi/2,np.pi)])
    out=[]
    for t in angles:
        p=np.array([np.cos(t),np.sin(t)])
        v=np.r_[0,0,-p[1],p[0]]
        V=np.outer(v,v)
        spectrum=eigvalsh(sym(A@V),sym(A))
        lo=max(-1.,-1/max(spectrum))
        hi=-1/min(spectrum)
        lo+=1e-8
        hi-=1e-8
        def d(x):
            return inner(full_value(A,np.eye(4)+x*V,True)[1],V)
        assert d(lo)<0<d(hi)
        x=brentq(d,lo,hi,xtol=1e-14)
        P=np.eye(4)+x*V
        val=stationary(A,P)
        assert val<=orig+2e-12
        c,u=curves(A,P,H,.25)
        c0,u0=curves(A,np.eye(4),H,.25)
        assert np.max(abs((u-u0)@p))<1e-13
        if abs(np.sin(t))>1e-8 and min(abs(roots+np.cos(t)/np.sin(t)))<1e-7:
            assert abs(x)<1e-10
        out.append(dict(theta=t,direction1=p[0],direction2=p[1],completion=x,cost=val))
    csvwrite("probe_angle",out)
    assert sum(abs(p["cost"]-orig)<1e-11 for p in out)>=2
    # This old check must fail: two trial covariances have a largest
    # eigenvalue above 2. The corrected exact certificate uses 3.
    xmax={k:float(np.linalg.eigvalsh(asmat(v["P"]))[-1]) for k,v in report["rows"].items()}
    assert xmax["passive"]>2 and xmax["first"]>2 and max(xmax.values())<3
    return dict(full=orig,root_degrees=np.sort(np.mod(np.arctan(roots)*180/np.pi+90,180)).tolist(),
                discarded_bound=2,verified_bound=3,trial_max_eigenvalues=xmax)


def scalar():
    rows=[]
    for r in np.unique(np.r_[np.geomspace(1e-5,.9,120),.01,.25,.5,.75]):
        full=full_target(r)
        x=4/(r+np.sqrt(17*r*r-24*r+16))
        A=block(np.array([[np.sqrt(r)],[0.]]), np.array([[1.,-1.],[1.,1.]]))
        P=np.diag([1.,1.,x])
        H=np.eye(3)[:1]
        assert abs(full-stationary(A,P))<1e-11
        C=np.array([.2,.4,.7,1.,1.4,2.,3.2])
        for t in C:
            c,u=curves(A,P,H,t)
            assert abs(c.item()-np.exp(-t))<1e-12
            assert abs(u.item()-np.exp(-t)*(1-2*r*np.sin(t)))<1e-12
        # Two discounts, one hidden rate. The exact passive covariance is preserved.
        s1,s2=.5,2.
        z1,z2=scalar_target(s1,r),scalar_target(s2,r)
        b=(s2*z2-s1*z1)/(z1-z2)
        mass=z1*(s1+b)
        if mass<b:
            G=np.array([[np.sqrt(mass)]])
            B=np.array([[b]])
            assert abs(transfer(G,B,s2).item()-z2)<1e-12
            trial=entropy(block(G,B))
        else:
            trial=""
        single=scalar_lower(scalar_target(1.,r),1.)
        # The positive critical point of the one-discount problem can also
        # be found by a scalar numerical minimization over the hidden rate.
        z=scalar_target(1.,r)
        obj=lambda b:(1+b)*z*(1+b)/(b-z*(1+b))
        u=minimize_scalar(obj,method="bounded",bounds=(z/(1-z)+1e-10,20.))
        assert abs(u.fun-single)<1e-9
        rows.append(dict(r=r,full=full,trial=entropy(A),one=single,two_upper=trial,three_lower=robust(.5,1.,2.,0.)))
    csvwrite("scalar",rows)
    rows=[]
    for e in np.unique(np.r_[np.arange(0.,.07001,.00025),1/91,threshold(.1,middle(.1,10.),10.)]):
        for a,c in [(.5,2.),(.1,10.)]:
            y=middle(a,c) if a<.5 else 1.
            rows.append(dict(early=a,middle=y,late=c,relative=e,lower=robust(a,y,c,e)))
    csvwrite("tolerance",rows)
    zrows=[]
    for w in np.geomspace(1.05,1e3,151):
        x,z=1/w,w
        y=middle(x,z)
        res=minimize_scalar(lambda y:-threshold(x,y,z),method="bounded",bounds=(x,z))
        assert abs(threshold(x,y,z)+res.fun)<1e-9
        zrows.append(dict(earliest=x,latest=z,center=y,tolerance=threshold(x,y,z)))
    csvwrite("placement",zrows)
    return dict(middle=middle(.1,10.),optimal_band=threshold(.1,middle(.1,10.),10.),
                limiting_tolerance=(4*np.sqrt(2)-5)/7,default_tolerance=1/91)


def matrix(rng,report):
    Z=asmat(report["Z"])
    H,hist=optimize(Z,1)
    G,B=complete(Z,1,H)
    exact_check(entropy(block(G,B)),report)
    assert np.max(abs(H-asmat(report["H"])))<1e-12
    csvwrite("newton_one",[dict(iteration=int(j),value=v,gradient_norm=g,H_min=h,T_min=t)
                           for j,v,g,h,t in hist])
    rows=[]
    for x in np.geomspace(1e-5,1,91):
        for name,Y in [("normal",.3*np.array([[1.,1.],[-1.,1.]])),("asymmetric",Z),
                       ("symmetric",sym(Z))]:
            W=x*Y
            r,h=optimize(W,1.)
            g,b=complete(W,1.,r)
            L=entropy(block(g,b))
            J=np.linalg.solve(sym(Y),skew(Y))
            floor=-4*np.trace(J@J)
            assert L+1e-10>=floor
            if name=="normal":
                p=q=.3*x
                v=8*(p*(p*p+q*q)+q*q)/(p-p*p-q*q)**2
                assert abs(v-L)<1e-10
            rows.append(dict(model=name,amplitude=x,value=L,limit=floor))
    csvwrite("weak",rows)
    return dict(value=entropy(block(G,B)),G=G.tolist(),B=B.tolist())


def equal_pair():
    rows=[]
    for z in np.geomspace(1e-8,.01,61):
        a,c=1.,4.
        l=np.sqrt(a*c)
        b=1/np.sqrt(z)
        u=(a+l)*(c+l)
        r=z*(a+c+l+b)
        G=np.array([[np.sqrt(r)],[0.]])
        B=np.array([[b,np.sqrt(u)],[-np.sqrt(u),l]])
        for t in (a,c):
            assert abs(transfer(G,B,t).item()/z-1)<1e-10
        s=entropy(block(G,B))
        w=entropy(B)
        assert s>=w>=9.
        assert abs(s-w-(1+b+u/b)*r/(b-r))<1e-9
        rows.append(dict(signal=z,b=b,upper=s,hidden=w,lower=9.))
    csvwrite("equal_pair",rows)


def random_tests(rng):
    rows=[]
    for n in (2,3,5,9):
        for m in (1,2,3):
            for trial in range(20):
                def rand(*shape):
                    return rng.normal(size=shape)
                X=rand(n,n)
                D=.4*np.eye(n)+X@X.T/n
                J=skew(rand(n,n))
                B=D+J
                G=rand(n,m)
                G*=rng.uniform(.04,.8)/np.linalg.norm(np.linalg.solve(np.linalg.cholesky(D),G),2)
                A=block(G,B)
                H=np.eye(m+n)[:m]
                cost=entropy(A)
                assert cost>=entropy(B)
                err=0.
                for samples in [[.7],[.4,2.],[.5,1.,2.]]:
                    g,b=cut(G,B,samples)
                    held=entropy(block(g,b))
                    assert held<=cost+1e-9
                    assert len(b)<=len(samples)*m
                    for s in samples:
                        Z=transfer(G,B,s)
                        err=max(err,np.linalg.norm(Z-experiment(A,H,s)),
                                np.linalg.norm(Z-transfer(g,b,s)))
                        inv=np.linalg.pinv(sym(Z),rcond=1e-12)
                        floor=-4*s*np.trace((inv@skew(Z))@(inv@skew(Z)))
                        assert floor<cost+1e-8
                        if m==1:
                            assert scalar_lower(Z.item(),s)<=held+1e-9
                        if len(samples)==1 and n>=m:
                            V=np.linalg.solve(b+s*np.eye(m),g)
                            assert abs(held-one(Z,s,V.T@V))<1e-6
                assert err<1e-10
                if trial<2:
                    # Recover a matrix discount by integrating the impulse in time.
                    v=quad_vec(lambda t: np.exp(-.7*t)*H@expm(-t*A)@sym(A)@H.T,
                               0.,80.,epsabs=1e-11,epsrel=1e-11)[0]
                    err=max(err,np.linalg.norm((np.eye(m)-1.7*v)/2-transfer(G,B,.7)))
                    assert err<1e-10
                # Symmetric and antisymmetric parts of the inverse drift
                # supply the independent geodesic curvature computation.
                U=np.linalg.inv(A)
                S=sym(U)
                W=np.linalg.inv(S)
                J=skew(U)
                V=sym(rand(n+m,n+m))
                V/=np.linalg.norm(V)
                d=(J@V-V@J)/2
                dd=(S@V@V-2*V@S@V+V@V@S)/4
                acc=np.trace(2*W@d@W@d@W-W@dd@W)
                assert acc>0
                step=.0005
                approx=(full_value(A,expm(step*V))+full_value(A,expm(-step*V))-2*cost)/(step*step)
                discrepancy=abs(acc-approx)/(1+acc)
                assert discrepancy<1e-4
                rows.append(dict(n=n,m=m,trial=trial,cost=cost,last_projection=held,
                                 max_error=err,curvature=acc,relative_plus_one=discrepancy))
    csvwrite("random",rows)
    return dict(count=len(rows),max_error=max(a["max_error"] for a in rows),
                max_acceleration_discrepancy=max(a["relative_plus_one"] for a in rows))


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact.run()
    q=json.loads((ROOT/"exact.json").read_text(encoding="utf-8"))
    rng=np.random.default_rng(SEED)
    val=dict(versions=dict(python=sys.version.split()[0],numpy=np.__version__,scipy=scipy.__version__),
             seed=SEED,passive=passive(q["complete_data"]),scalar=scalar(),matrix=matrix(rng,q["one_discount"]),
             checks=random_tests(rng))
    equal_pair()
    val["finite"]=finite.test()
    negative.test(q["complete_data"]["rows"])
    val["algebraic_identities"]=identities.run()
    windows=[]
    for u in q["finite_time"]["readings"]:
        s=float(F(u["s"]))
        z=float(F(u["z"]))
        A=block(np.array([[.1],[0.]]),np.array([[1.,-1.],[1.,1.]]))
        C=np.eye(3)[:1]
        def kernel(t):
            c,v=curves(A,np.eye(3),C,t)
            return (1+s)*np.exp(-s*t)*(c-v).item()/2
        center,error=quad_vec(kernel,0.,16.,epsabs=1e-13,epsrel=1e-13)
        assert abs(center-z)<1e-5 and error<1e-12
        windows.append(dict(s=s,z=z,finite=center,quad_error=error,
                            cap_tail_bound=float(F(u["tail"])),budget=float(F(u["budget"]))))
    csvwrite("window",windows)
    dump("diagnostics",val)
    print(val,flush=True)


if __name__=="__main__":
    run()
