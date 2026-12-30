"""Independent small cases and rejection tests for the published tables."""
import math,os,csv,copy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
from flint import ctx,arb
from build import load
from bounds import get,edges,pairs
from grid import table,trial_ok,mesh_ok,margins,CASES
from enclosures import occupation,modal_weights,functional
from mesh import pieces,grid
from untimed import kernel
from modes import modes
ctx.prec=160
rng=np.random.default_rng(190032)
computations=[]

def report(key,count,err=0.,tol=1.e-11):
    assert count>0 and 0<=err<tol,(key,err)
    computations.append(dict(check=key,count=count,max_error=f"{err:.3e}",limit=f"{tol:.1e}"))
def lower_convolution():
    errors=[]
    for n in range(1,15):
        for m in sorted(set((0,n-1,n,n+1,2*n))):
            k=rng.random(m+1)/(2*m+1)
            a=rng.random(n+1);b=a*0.
            q=a.copy()
            g=1+rng.random(n+1);obs=rng.random(n+1)
            steps=6;fees=rng.random(steps)*.12
            for j in range(steps-1,-1,-1):
                q=np.minimum(obs,fees[j]*g+np.array([
                    sum(k[abs(l-i)]*q[abs(l)] for l in range(-n,n+1) if abs(l-i)<=m)
                    for i in range(n+1)]))
            load().lower(n,m,steps,fees,k,g,obs,a,b)
            errors.extend(abs(a-q))
    report("nonperiodic convolution, endpoint included",len(errors),max(errors))
def exit_recurrence():
    errors=[]
    for n in range(2,18):
        steps=12;p=.45
        g=1+rng.random(n+1);obs=rng.random(n+1)
        a=obs.copy();b=a*0
        ends=np.array([1,3,5,9,steps],dtype=np.int32)
        pay=np.array([.07,.06,.04,.03,.01])
        expanded=np.repeat(pay,np.diff(np.r_[0,ends]))
        gs=g[np.abs(np.arange(-n,n+1))]
        price=obs[np.abs(np.arange(-n,n+1))]
        q=price.copy()
        for c in reversed(expanded):
            q[1:-1]=np.minimum(price[1:-1],c*gs[1:-1]+p*(q[2:]+q[:-2]))
        load().upper(n,steps,len(ends),ends,pay,g,obs,p,a,b)
        errors.extend(abs(q[n:]-a))
    report("exit signs on the doubled lattice",len(errors),max(errors))
def hats():
    errors=[]
    for t in [.00001,.00025,.0015]:
        h=1/500
        k=kernel(arb(str(t)),arb(1)/500,50)
        for i in range(min(len(k),25)):
            D=i*h
            f=lambda z:(math.sinh(4*(h-abs(z-D)))/math.sinh(4*h)
                        *math.exp(-8*t-z*z/(2*t))/math.sqrt(2*math.pi*t))
            s=quad(f,D-h,D+h,points=[D],epsabs=1.e-14)[0]
            errors.append(abs(k[i]-s))
    report("hat quadrature",len(errors),max(errors))
def free_field():
    u=np.arange(-31,32);a,b=np.meshgrid(u,u,indexing="ij")
    f=(1-abs(a)/32)*(1-abs(b)/32)*.875
    f[31,31]=1.
    k=np.sqrt(16+(a*a+b*b)*4*np.pi**2)
    assert abs(f.sum()-896.125)<1.e-13
    assert abs((f*f).sum()-1-sum(float(w) for _,w in modes(160)))<1.e-10
    report("signed Fourier square",f.size)
    x,y=grid(128,0),grid(128,1)
    w=occupation(x,y)
    for m in range(240):
        i,j,l=rng.integers(0,128,size=3)
        v,t,z=[rng.uniform(a[b],a[b+1]) for a,b in [(x,i),(y,j),(y,l)]]
        true=(f/k*np.exp(-v*k)*np.cos(2*np.pi*(t*a+z*b))).sum()
        assert 0<true and true<=w[i,j,l]
    report("direct occupation samples inside cell bounds",240)
    # For a constant test function the initial law has mass one.
    X=np.zeros((1,129,129,8))
    X[0,:,:,0]=1.
    r=modal_weights(y)
    report("initial mass, exact polynomial rule",1,abs(functional(X,r)-1.))
    # Reconstruct h_{00},h_{10} weights independently with Gauss integration.
    errs=[]
    t,v=np.polynomial.legendre.leggauss(32)
    t=(t+1)/2;v/=2
    for j in [0,1]:
        W=np.zeros((2,len(y)))
        for i,h in enumerate(np.diff(y)):
            u=t*h+y[i];f=(32*(np.sinc(32*u)/np.sinc(u))**2 if j else 1.)
            W[0,i]+=h*np.sum(v*f*(1-t)**2*(1+2*t))
            W[1,i]+=h**2*np.sum(v*f*t*(1-t)**2)
            W[0,i+1]+=h*np.sum(v*f*t**2*(3-2*t))
            W[1,i+1]-=h**2*np.sum(v*f*t**2*(1-t))
        errs.extend(abs(W-r[j]).ravel())
    report("modal weights, 32 point Gauss comparison",len(errs),max(errs))

def tensor_cells():
    # Compare a directly differentiated Hermite polynomial against the C bounds.
    E=[];P=[]
    x=np.linspace(0,.875,4);y=np.linspace(0,.5,4);n=3
    v,w=np.polynomial.legendre.leggauss(6);v=(v+1)/2;w=w/2
    a,b,c=np.meshgrid(v,v,v,indexing="ij")
    W=np.einsum("i,j,k->ijk",w,w,w)
    def factor(z,h,k):
        return ([1-3*z**2+2*z**3,h*z*(1-z)**2,3*z**2-2*z**3,h*z**2*(z-1)]
                if not k else [(-6+12*z)/h**2,(-4+6*z)/h,(6-12*z)/h**2,(-2+6*z)/h])
    # Each test uses a fixed sign for the cell residual.
    for z in range(4):
        V=rng.uniform(-.00003,.00003,size=(4,4,4,8))
        if z==1: V[:,:,:,0]+=.03
        if z==2: V[:,:,:,0]+=.05
        if z==3: V[:,:,:,0]+=.027
        V[0,:,:,[1,3,5,7]]=0
        V[:,0,:,[2,3,6,7]]=0
        V[:,-1,:,[2,3,6,7]]=0
        V[:,:,0,4:]=0
        V[:,:,-1,4:]=0
        trial_ok(V,n)
        G=np.ones((n,4));O=G*.2;F=G/4
        R=np.zeros(n);ERR=np.zeros((n,2))
        S=np.zeros((n,12));eta=np.arange(1,6)*.0001
        WW=np.ones((n,n,n))
        load().audit(n,x,y,V,G,O,F,ERR,R,WW,S,eta)
        for i,j,k in np.ndindex(n,n,n):
            T=np.empty((4,4,4))
            for l,m,r in np.ndindex(4,4,4):
                T[l,m,r]=V[i+l//2,j+m//2,k+r//2,l%2+2*(m%2)+4*(r%2)]
            hs=[x[i+1]-x[i],y[j+1]-y[j],y[k+1]-y[k]]
            def evald(der):
                L=[np.array(factor(z,h,d==der)) for d,(z,h) in enumerate(zip([a,b,c],hs))]
                return np.einsum("abc,aijk,bijk,cijk->ijk",T,*L)
            D=8*evald(-1)-sum(evald(d) for d in range(3))/2-(.125+.875/16)
            assert D.min()>0 or D.max()<0
            P.append(8*math.prod(hs)*np.sum(W*np.maximum(D,0)))
            E.append(8*math.prod(hs)*np.sum(W*np.maximum(-D,0)))
        assert abs(sum(P[-27:])-S[:,1].sum())<1.e-11
        assert abs(sum(E[-27:])-S[:,4].sum()+S[:,3].sum())<1.e-11
    report("64-term Hermite controls, signed volume",len(P))

def constant_checks():
    from untimed import scalar
    from scipy.optimize import brentq
    errors=[]
    for L in [250,750,1230,1285,1425,1580]:
        a,d=scalar(arb(L)/1000)
        r=brentq(lambda z:z+math.sinh(z)-16*L/1000,0,6,xtol=2.e-15)
        errors.append(abs(float(a)-r))
        errors.append(abs(float(d)-r*math.tanh(r/2)/32-L/1000/(1+math.exp(r))))
    report("constant clock reference",len(errors),max(errors))

def accepted(nodes,slabs,tests):
    n,L=int(nodes["n"]),int(nodes["L"])
    assert (n,L) in CASES and int(nodes["cells"])==n**3
    assert len(slabs)==n and len(tests)==5
    for a in slabs+tests:
        assert int(a["n"])==n and int(a["L"])==L
    assert [int(a["i"]) for a in slabs]==list(range(n))
    assert np.max(np.abs(np.array([float(q["x_hi"]) for q in slabs])-grid(n,0)[1:]))<1.e-12
    assert 0<=float(nodes["exit_max"])<1.e-6
    assert abs(max(float(a["excess"]) for a in slabs)-float(nodes["excess"]))<1.e-11
    for key in ["positive","source","arithmetic"]:
        assert abs(sum(float(a[key]) for a in slabs)-float(nodes[key]))<2.e-10
        assert float(nodes[key])>=0
    u=float(nodes["centre"])
    assert .195<u<.21
    l=u-sum(float(nodes[key]) for key in ["excess","positive","source","arithmetic"])-5.e-8
    assert -1.e-11<=l-int(nodes["lb_nano"])*1.e-9<=1.01e-9
    for j,row in enumerate(tests):
        assert int(row["margin_ppm"])==margins(n)[j]
        agg=sum(float(a["charge"+str(j)]) for a in slabs)
        assert abs(agg-float(row["charge"]))<2.e-10 and 0<=agg<1
        v=u+float(row["charge"])+int(row["margin_ppm"])*1.e-6+5.e-8
        assert -1.e-11<=float(row["padded_upper"])-v<=1.01e-9
    assert int(nodes["ub_nano"])==min(Q(r["padded_upper"])*10**9 for r in tests)
    assert int(nodes["lb_nano"])<int(nodes["ub_nano"])

def across():
    allrows=get("continuous.csv")
    assert [(int(r["n"]),int(r["L"])) for r in allrows]==CASES
    assert sum(int(r["cells"]) for r in allrows)==63700992
    layers=get("layers.csv");tests=get("margins.csv")
    assert len(layers)==1536 and len(tests)==40
    cases=[]; start=0
    for j,r in enumerate(allrows):
        n=int(r["n"])
        cases.append((r,layers[start:start+n],tests[5*j:5*j+5]))
        accepted(*cases[-1])
        start+=n
    for i,(key,r) in enumerate(zip(CASES,get("iterations.csv"))):
        assert int(r["n"])==key[0] and int(r["L"])==key[1]
        assert 0<=float(r["residual"])<9.e-11 and 0<int(r["cycles"])<=86
    for r in get("slices.csv"):
        a,b,c=map(float,(r["left"],r["midpoint"],r["right"]))
        assert 0<=a<b<c<=7 and abs(a+c-2*b)<2.1e-10
        assert .125<=float(r["r"])<=896.125
    cover=get("threshold_cover.csv")
    assert len(cover)==85 and float(cover[0]["lo"])==0 and float(cover[-1]["hi"])==24
    assert all(a["hi"]==b["lo"] for a,b in zip(cover,cover[1:]))
    assert all(float(t["slack_lower"])>0 for t in cover)
    fees=get("fees.csv")
    assert len(fees)==13755 and fees[0]["start"]=="0" and int(fees[-1]["end"])==401408
    assert all(a["end"]==b["start"] and float(a["pay"])>=float(b["pay"])>0
               for a,b in zip(fees,fees[1:]))
    controls=get("hats.csv")
    assert len(controls)==56 and all(0<float(r["retained"])<=float(r["exact"]) for r in controls)
    return cases

def envelope():
    rows=get("envelopes.csv")
    panels=get("panels.csv")
    assert [r["view"] for r in rows]==["full","stripped"] and len(panels)==24
    for row,lo,up in zip(rows,["continuous.csv","lower.csv"],["continuous.csv","upper.csv"]):
        low,high,left,right=(Q(row[k]) for k in ["low","high","lam_lo","lam_hi"])
        xs=pairs(get(lo),"lb_nano");ys=pairs(get(up),"ub_nano")
        assert low==max(t for _,t in xs)
        ps=[p for p in panels if p["view"]==row["view"]]
        assert high==max(Q(p["upper"]) for p in ps)
        assert Q(ps[0]["left"])==left and Q(ps[-1]["right"])==right
        assert all(a["right"]==b["left"] for a,b in zip(ps,ps[1:]))
        for d in ps:
            a,b,t,h=(Q(d[k]) for k in ("left","right","peak","upper"))
            assert a<=t<=b
            # Direct LP dual check at the claimed upper envelope. Every line
            # must be above h at t. Slopes of active lines constrain both sides.
            lines=[((u-l)/(x-y),u,x) for x,u in ys for y,l in xs if y<x<=a or b<=x<y]
            heights=[(u+m*(t-x),m) for m,u,x in lines]
            assert len(lines)==int(d["lines"]) and min(v for v,_ in heights)==h
            assert t==a or any(m>=0 and v==h for v,m in heights)
            assert t==b or any(m<=0 and v==h for v,m in heights)
    assert Q(".20602478")<Q(rows[0]["low"])<Q(rows[0]["high"])<Q(".207798535")
    assert Q(".37243762")<Q(rows[1]["low"])<Q(rows[1]["high"])<Q(".373033763")
    return rows

def rejects(cases):
    out=[]
    for p,keys in enumerate([["cells","centre","lb_nano","ub_nano","source","arithmetic",
                              "exit_max","L","positive","excess"],["i","x_hi","positive",
                              "arithmetic","source","charge0","charge1","charge2","charge3",
                              "charge4","L"],["margin_ppm","charge","padded_upper","L"]]):
        for j,key in enumerate(keys):
            r=copy.deepcopy(cases[j%len(cases)])
            target=r[0] if p==0 else r[p][0]
            target[key]="901277413"
            try:accepted(*r)
            except AssertionError:
                out.append(dict(check="table_"+str(p),field=key,result="rejected"))
            else:raise RuntimeError("undetected "+key)
    V=np.zeros((5,5,5,8))
    trial_ok(V,4)
    for j in range(1,8):
        r=V.copy();r[0,0,0,j]=.01
        try:trial_ok(r,4)
        except AssertionError:
            out.append(dict(check="reflection",field=j,result="rejected"))
        else:raise RuntimeError("undetected derivative")
    for i,val in [(0,.0001),(3,.07),(15,float("nan")),(20,.113113),(128,.7)]:
        x,y=grid(128,0),grid(128,1)
        x[i]=val
        try:mesh_ok(x,y,128)
        except AssertionError:
            out.append(dict(check="mesh",field=i,result="rejected"))
        else:raise RuntimeError("undetected mesh change")
    table("rejections.csv",out)
    return len(out)

def main():
    lower_convolution();exit_recurrence();hats();free_field();tensor_cells();constant_checks()
    table("independent.csv",computations)
    cases=across()
    print(sum(t["count"] for t in computations),"independent checks",rejects(cases),"alterations rejected")
    rows=envelope()
    val={r["quantity"]:tuple(Q(int(r[k]),10**15) for k in ["lower_1e15","upper_1e15"])
         for r in get("thresholds.csv")}
    lo,hi=Q(rows[0]["low"]),Q(rows[0]["high"])
    comp=[]
    for key,(a,b) in dict(fixed=val["log4"],original=val["old_mixture"],
                          best_mixture=val["best_mixture"],
                          stripped=(Q(rows[1]["low"]),Q(rows[1]["high"]))).items():
        comp.append(dict(reference=key,low=a,high=b,gain_lo=1-hi/a,gain_hi=1-lo/b))
    assert Q(".4824")<comp[1]["gain_lo"]<comp[1]["gain_hi"]<Q(".4869")
    assert Q(".4420")<comp[-1]["gain_lo"]<comp[-1]["gain_hi"]<Q(".4478")
    table("comparisons.csv",comp)
    print("Checked all 24 rational envelopes and both time intervals.")
if __name__=="__main__":
    if "MOVIE_KERNELS" in os.environ:
        main()
    else:
        from build import run_one
        run_one("audit.py")
