"""Independent review of the single-observed-bond bounds.
Run in the temporary reviewer directory. Requires mpmath, networkx, numpy, scipy.
"""
import json,math
from pathlib import Path
import numpy as np
import networkx as nx
import mpmath as mp
from scipy.linalg import eig,eigvals
from scipy.optimize import brentq
from collections import Counter

def check(flag,info):
    if not flag:
        raise AssertionError(str(info))

def phi_num(a,L):
    if not L: return a
    z=math.expm1(a)
    def station(u):
        return L*(math.log(z)-math.log(-math.expm1(-u)))+a-u+2*(math.log1p(math.exp(-a))-math.log1p(math.exp(-u)))
    u=brentq(station,a,2+(L+1)*a,xtol=1e-14)
    al=math.tanh(a/2)/math.tanh(u/2)
    lx=math.log(z)-math.log(-math.expm1(-u))
    return (L+1)*lx-math.log(al)-L*math.expm1(lx)/z

def mpbound(a,L):
    a=mp.mpf(a)
    A=1/mp.expm1(a)
    C=1+A
    def residual(u):
        lx=mp.log(mp.expm1(a))-mp.log(-mp.expm1(-u))
        return L*lx+a-u+2*(mp.log1p(mp.exp(-a))-mp.log1p(mp.exp(-u)))
    lo=a;hi=2+(L+1)*a
    for _ in range(275):
        md=(lo+hi)/2
        if residual(md)>0: lo=md
        else: hi=md
    u=(lo+hi)/2
    y=1/mp.expm1(u)
    s=A-y
    x=(1+y)/A
    al=mp.tanh(a/2)/mp.tanh(u/2)
    b=(L+1)*mp.log(x)-mp.log(al)
    bound=b-L*(1+y-A)
    D=lambda z,w:z*mp.log(z/w)-z+w
    primal=a+D(1+y,al*C)+D(y,al*A)+L*D(1+y,A)
    check(abs(primal-bound)<mp.mpf('1e-45'),("dual",a,L,primal-bound))
    check(0<s<=min(1,A),("s",a,L,s))
    check(a<bound<(L+1)*a,("range",a,L,bound))
    return dict(u=u,s=s,x=x,b=b,bound=bound,psi=bound-a)

def edge_maps(W):
    n=len(W)
    Q=W-np.diag(W.sum(axis=1))
    X=Q[2:,2:]
    gap=-max(np.real(eigvals(X)))
    def moments(th):
        G=np.linalg.inv(th*np.eye(n-2)-X)
        U=W[:2,2:]@G@W[2:,:2]
        T=W[:2,2:]@G@G@W[2:,:2]
        T2=2*W[:2,2:]@G@G@G@W[2:,:2]
        m=T/U
        v=T2/U-m*m
        return U,m,v

    U,m,_=moments(0.)
    p,q=W[0,1],W[1,0]
    a=np.log(p*U[1,0]/(q*U[0,1]))
    if a<0:
        ind=np.r_[1,0,2:n]
        return edge_maps(W[np.ix_(ind,ind)])
    sta=Q.T.copy()
    sta[-1,:]=1
    pi=np.linalg.solve(sta,np.eye(n)[-1])
    j=pi[0]*p-pi[1]*q
    check(j>0 and np.all(pi>0),("flux",a,j,pi))
    graph=nx.Graph(W)
    graph.remove_edge(0,1)
    paths=[set(z[1:-1]) for z in nx.all_simple_paths(graph,0,1)]
    L=max(len(P-T) for P in paths for T in paths)
    dist=nx.single_source_shortest_path_length(graph,0)
    h=np.array([min(dist[i],dist[1])/(dist[1]+1) for i in range(n)])
    tilt=h[None,:]-h[:,None]
    tilt[0,1]-=1
    tilt[1,0]+=1
    def perron(b):
        M=Q*np.exp(b*tilt)
        lam,vl,vr=eig(M,left=True,right=True)
        t=np.argmax(np.real(lam))
        l=vl[:,t].real
        r=vr[:,t].real
        d=l@(tilt*M)@r/(l@r)
        return lam[t].real,d

    hi=a
    while perron(hi)[1]<j:
        hi*=1.5
    b=brentq(lambda x:perron(x)[1]-j,0,hi,xtol=1e-13)
    val=perron(b)[0]
    H=b*j-val
    expected=j/(1+j*(m[0,1]-m[1,0]))
    err=abs(expected-perron(a)[1])/max(1,abs(expected))
    upper=phi_num(a,L)*j
    check(abs(perron(a)[0])<1e-8 and err<1e-8,("derivative",a,j,L,err))
    check(H<=upper+3.e-8 and H>=a*j-3.e-8,("bound",H,upper,a*j,L))
    mv=0.
    for th in (-.995,-.70,0,.10,3,20):
        U,mt,vt=moments(th*gap)
        for i,k in ((0,1),(1,0)):
            lhs=max(0,mt[i,k]-mt[k,i])**2
            rhs=L*vt[i,k]
            diff=(lhs-rhs)/max(1,abs(lhs),abs(rhs))
            check(diff<1.e-8,("variance",th,lhs,rhs,L))
            mv=max(mv,diff)
    return dict(n=n,L=L,a=float(a),e=float(np.log(pi[0]*p/(pi[1]*q))),j=float(j),H_over_j=float(H/j),upper=float(upper/j),
                B=float(a*j),H=float(H),b=float(b),theta=float(val),
                dmu=float(m[0,1]-m[1,0]),deriv_err=err,mv_err=float(mv))

def sample(expanded=False):
    rng=np.random.default_rng(132211)
    cases=[]
    for n in range(3,10):
        for idx in range(82):
            W=np.zeros((n,n))
            def link(u,v):
                W[u,v],W[v,u]=np.exp(rng.uniform(-2.8,2.8,size=2))
            link(0,1)
            link(0,2)
            link(2,1)
            for i in range(3,n):
                link(i,rng.integers(0,i))
            density=rng.uniform(0,.38)
            for i in range(n):
                for v in range(i):
                    if W[i,v]==0 and rng.random()<density:
                        link(i,v)
            cases.append(edge_maps(W))
    if expanded: return cases
    nonlinear=[z for z in cases if z["L"] and z["B"]>1e-8]
    return dict(count=len(cases),L_counts=dict(Counter(z['L'] for z in cases)),
                largest_derivative_error=max(z["deriv_err"] for z in cases),
                largest_mv_residual=max(z["mv_err"] for z in cases),
                largest_bound_residual=max((z["H_over_j"]-z["upper"])*z["j"] for z in cases),
                positive_tilt_count=sum(z['theta']>1e-8 for z in cases),
                negative_tilt_count=sum(z['theta']< -1e-8 for z in cases),
                strongest_gain=max(nonlinear,key=lambda z:z["H"]/z["B"]))

def two_moments():
    W=np.zeros((5,5))
    W[0,1],W[1,0]=2,1
    W[0,2]=W[1,2]=W[2,1]=W[2,0]=1
    W[0,3]=1
    W[1,4]=2
    W[3,0]=W[3,4]=W[4,3]=W[4,1]=8/3
    r=edge_maps(W)
    check(abs(r["a"]-math.log(14/5))<1e-10 and abs(r["B"]-r["H"])<1e-10,"same means")
    return r


def sharp_eval(a,L,e,data):
    """Compute the Schur determinant directly with reciprocal perturbations."""
    r=mp.exp(a)
    M=1/e
    n=L+3
    delta=e**5
    W=mp.matrix(n)
    def link(i,j,w):
        W[i,j],W[j,i]=w,delta
    link(1,2,r)
    link(2,0,1)
    link(0,3,1)
    for i in range(3,n):
        link(i,(i+1 if i+1<n else 1),e)
    Z=W[2:,2:]
    for i in range(2,n): Z[i-2,i-2]=-sum(W[i,j] for j in range(n))
    def U(th):return W[:2,2:]*(mp.eye(n-2)*th-Z)**-1*W[2:,:2]
    U0=U(0)
    p=r*M*U0[0,1]/U0[1,0]
    q=M
    V=[sum(W[i,j] for j in range(n)) for i in range(2)]
    W[0,1],W[1,0]=p,q
    a_red=mp.log(p*U0[1,0]/(q*U0[0,1]))
    check(abs(a-a_red)<mp.mpf('1e-70'),"affinity correction")
    ratio=(q+U0[1,0])/(p+U0[0,1])
    inj=mp.matrix([[ratio,1]])
    occ=inj*W[:2,2:]*(-Z)**-1
    den=1+ratio+sum(occ)
    j=(ratio*p-q)/den
    b=data["b"]
    def det(th):
        Ut=U(th)
        return ((th+p+V[0]-Ut[0,0])*(th+q+V[1]-Ut[1,1])
          -(p*mp.exp(-b)+Ut[0,1])*(q*mp.exp(b)+Ut[1,0]))
    z0=e*(data["x"]-1)
    check(det(0)<0 and z0>0,("positive tilt",a,e,L,z0,det(0)))
    th=mp.findroot(det,(z0,z0*mp.mpf('1.00001')),tol=mp.mpf("1e-80"),maxsteps=80,verify=False)
    residual=abs(det(th))/((1+q+r)*(1+p))
    check(th>0 and residual<mp.mpf('1e-55'),("root",a,L,e,th,residual))
    lower=b-th/j
    check(lower<=data["bound"]+mp.mpf('1e-50'),("excess",lower,data["bound"]))
    return dict(e=mp.nstr(e,3),a=mp.nstr(a,10),L=L,bound=mp.nstr(data["bound"],24),
                direct=mp.nstr(lower,24),gap=mp.nstr(data["bound"]-lower,10),
                j=mp.nstr(j,12),theta=mp.nstr(th,12),residual=mp.nstr(residual,4))

def asymptotic():
    mp.mp.dps=138
    base=mp.log(2)
    Aset=[mp.mpf('1e-9'),mp.mpf('1e-4'),mp.mpf('.1'),base-mp.mpf('1e-12'),base,base+mp.mpf('1e-12'),mp.mpf("1.5"),mp.mpf("12"),mp.mpf("85")]
    ls=(1,2,6,20,100,2000,10**6)
    table=[]
    for a in Aset:
        prev=a
        for L in ls:
            z=mpbound(a,L)
            check(z["bound"]>prev,("size monotonicity",a,L))
            prev=z["bound"]
            if a<mp.mpf("1e-6"):
                check(abs(z["psi"]/a**3-mp.mpf(".25"))<mp.mpf('1e-7'),"small-affinity law")
            table.append(dict(a=mp.nstr(a,20),L=L,bound=mp.nstr(z["bound"],25),
                       H_over_B=mp.nstr(z["bound"]/a,20),psi=mp.nstr(z["psi"],18),
                       log_ratio=mp.nstr(z["u"],12)))
    scale=[]
    for xi in (-2,-1,0,1,2):
        for L in [100,10**4,10**6,10**10]:
            a=base+xi/mp.sqrt(L)
            z=mpbound(a,L)
            target=mp.log(3)+2*max(0,xi)**2
            if L==10**10: check(abs(z["bound"]-target)<.003,"critical window")
            scale.append(dict(xi=xi,L=L,bound=float(z["bound"]),target=float(target)))
    reciprocal=[]
    for a in (mp.mpf('1e-4'),base,mp.mpf('1.5'),mp.mpf('12')):
        for L in (1,3,7):
            z=mpbound(a,L)
            last=None
            for e in map(mp.mpf,['1e-7','1e-12','1e-20']):
                s=sharp_eval(a,L,e,z)
                check(last is None or mp.mpf(s["gap"])<last,("convergence",s,last))
                last=mp.mpf(s["gap"])
                reciprocal.append(s)
    return dict(extreme=table,window=scale,reciprocal=reciprocal)

if __name__=="__main__":
    output={"same_means":two_moments(),"random":sample()}
    print(output,flush=True)
    output.update(asymptotic())
    print("numbers of tests",[(k,len(output[k])) for k in ("extreme","window","reciprocal")],flush=True)
    print("fixed data",output['reciprocal'][-1])
    Path("review06.json").write_text(json.dumps(output,indent=2,allow_nan=False),encoding="utf-8")
