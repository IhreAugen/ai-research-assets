"""Rational certificates. Python standard library only. Run with assertions enabled."""
import csv
import json
from fractions import Fraction as Q
from pathlib import Path

ROOT=Path(__file__).resolve().parent
A0=[[2,1,1,0],[-1,3,0,1],[1,-1,4,1],[1,-1,-2,5]]
Z0=[["1/5","2/25"],["-3/25","3/10"]]


def csvwrite(stem,rows):
    with (ROOT/(stem+".csv")).open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def dump(name,v):
    (ROOT/(name+".json")).write_text(json.dumps(v,indent=2,default=str)+"\n",encoding="utf-8",newline="\n")


def mat(a):
    return [[Q(x) for x in row] for row in a]


def eye(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]


def tr(A):
    return sum(x[i] for i,x in enumerate(A))


def T(A):
    return list(map(list,zip(*A)))


def plus(A,B,r=1):
    return [[a+r*b for a,b in zip(x,y)] for x,y in zip(A,B)]


def scale(a,A):
    return [[a*x for x in r] for r in A]


def sym(A):
    return scale(Q(1,2),plus(A,T(A)))


def mul(A,*others):
    for B in others:
        assert len(A[0])==len(B)
        A=[[sum(x*y for x,y in zip(row,col)) for col in T(B)] for row in A]
    return A


def norm1(A):
    return sum(abs(x) for row in A for x in row)


def inverse(A,spd=True):
    n=len(A)
    if spd:
        assert T(A)==A
    rows=[a+b for a,b in zip(A,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if rows[i][j])
        rows[i],rows[j]=rows[j],rows[i]
        d=rows[j][j]
        if spd:
            assert i==j and d>0
        rows[j]=[x/d for x in rows[j]]
        for k in range(n):
            if k!=j:
                rows[k]=[x-rows[k][j]*y for x,y in zip(rows[k],rows[j])]
    B=[x[n:] for x in rows]
    assert mul(A,B)==eye(n)
    return B


def fmt(z,places=12,up=False):
    u=10**places
    v=-int((-z*u)//1) if up else int(z*u//1)
    return ("-" if v<0 else "")+str(abs(v)//u)+"."+str(abs(v)%u).zfill(places)


def halves(z):
    return [fmt(z),fmt(z,up=True)]


def interval(lo,hi):
    assert lo<=hi
    return [fmt(lo),fmt(hi,up=True)]


def bisect(f,a,b,steps=120):
    a,b=Q(a),Q(b)
    assert f(a)<=0<=f(b)
    for _ in range(steps):
        x=(a+b)/2
        if f(x)<0:
            a=x
        else:
            b=x
    assert f(a)<=0<=f(b)
    return a,b


def geo(A,P):
    M=mul(A,P,T(A))
    D=sym(mul(A,P))
    W=inverse(D)
    val=tr(mul(W,M))-tr(A)
    grad=plus(mul(T(A),W,A),sym(mul(T(A),W,M,W)),-1)
    assert tr(mul(grad,P))==0
    return val,grad


def probes():
    A=mat(A0)
    C=eye(4)[:2]
    B=T(C)
    O=C+mul(C,A)
    b=T([C[0]])
    F=mul(A,b)
    R=T(C+T(F)+T(mul(A,F)))
    # Bounds use a left inverse of the first two observation blocks and a
    # right inverse from four independent reachability columns of orders 0..2.
    no=norm1(inverse(O,False))
    nr=norm1(inverse(R,False))
    rmax=Q(16) # sqrt(tr(A)*(tr(A)+4)) < 16.
    assert tr(A)*(tr(A)+4)<rmax*rmax
    top=2*no**2*(1+rmax**2)
    bottom=nr**2*(2+rmax**2+rmax**4)
    assert top<10**6 and bottom<10**8
    # Trial I/2<P<3I. Relative eigenvalues and their reciprocals are
    # <3*10^8. Use log(3*10^8)<21 from exp(1)>8/3.
    assert Q(8,3)**21>3*10**8
    vals={}
    cases=[
        ("passive",[2,3],["0.9170362","0.61588121","1.65466441"]),
        ("first",[3],["2.01614957"]),
        ("second",[2],["0.79070185"]),
        ("both",[],[])]
    for key,free,init in cases:
        P=eye(4)
        k=0
        for i,j in [(i,j) for i in free for j in free if i<=j]:
            P[i][j]=P[j][i]=Q(init[k])
            k+=1
        # Improve the witness by rational re-rounding of analytic Newton steps.
        for _ in range(3 if free else 0):
            P=refine(A,P,free,15)
        assert mul(P,B)==B
        for j in [2,3]:
            if j not in free:
                col=T([mul(C,A)[j-2]])
                assert mul(P,col)==col
        inverse(plus(P,eye(4),Q(-1,2)))
        inverse(plus(scale(3,eye(4)),P,-1))
        val,G=geo(A,P)
        assert 0<=val<4
        gsum=sum(abs(G[i][j]) for i in free for j in free)
        # | (P^(1/2) log(P^(-1/2) P* P^(-1/2)) P^(1/2))_ij | <= 63.
        err=63*gsum
        assert err<Q(1,10**11)
        vals[key]=dict(P=P,upper=val,lower=val-err,gap=err,interval=interval(val-err,val))
    f,G=geo(A,eye(4))
    assert f==Q(390,103)
    g,h,k=G[2][2],G[2][3],G[3][3]
    assert [g,2*h,k]==[Q(-8,159135)*c for c in [-9312,56525,24408]]
    assert g*k<h*h
    f0=lambda t:24408*t*t+56525*t-9312
    slopes=[interval(*bisect(lambda t:-f0(t),-3,-2)),interval(*bisect(f0,0,1))]
    assert vals["passive"]["upper"]<vals["first"]["lower"]<vals["second"]["lower"]<f
    return dict(A=A,C=C,observation_inverse_l1=no,reach_inverse_l1=nr,
                bound_on_P=top,bound_on_inverse=bottom,tangent_log_bound=21,
                rows=vals,reduced_gradient=[g,h,k],retained_line_slopes=slopes)


def refine(A,P,free,digits):
    n=len(P)
    pairs=[(i,j) for i in free for j in free if i<=j]
    E=[]
    for i,j in pairs:
        X=scale(0,eye(n))
        X[i][j]=X[j][i]=Q(1)
        E.append(X)
    val,G=geo(A,P)
    U=inverse(sym(mul(A,P)))
    V=mul(A,P,T(A))
    def derivative(W):
        Y=scale(-1,mul(U,sym(mul(A,W)),U))
        J=plus(plus(mul(Y,V,U),mul(U,V,Y)),mul(U,A,W,T(A),U))
        return plus(mul(T(A),Y,A),sym(mul(T(A),J)),-1)
    H=[[tr(mul(e,derivative(w))) for w in E] for e in E]
    rhs=[[-tr(mul(G,e))] for e in E]
    z=mul(inverse(H),rhs)
    for e,c in zip(E,z):
        P=plus(P,e,c[0])
    d=10**digits
    return [[Q(round(d*x),d) for x in row] for row in P]


def single_matrix():
    Z=mat(Z0)
    s=Q(1)
    L=mul(T(Z),Z)
    M=plus(sym(Z),L,-1)
    inverse(M)
    H=mat([[".07886018","-.00308004"],["-.00308004",".09332573"]])
    V=plus(L,scale(Q(1,2),plus(Z,T(Z),-1)))
    def calc(X):
        U=inverse(X)
        W=inverse(plus(M,X,-s))
        A=plus(L,mul(T(V),W,V))
        B=plus(L,mul(V,U,T(V)))
        value=tr(mul(U,A))+tr(mul(W,L))
        grad=plus(scale(s,mul(W,B,W)),mul(U,A,U),-1)
        def derivative(e):
            dU=scale(-1,mul(U,e,U))
            dW=scale(s,mul(W,e,W))
            dA=mul(T(V),dW,V)
            dB=mul(V,dU,T(V))
            def triple(a,b,da,db):
                return plus(plus(mul(da,b,a),mul(a,db,a)),mul(a,b,da))
            return plus(scale(s,triple(W,B,dW,dB)),triple(U,A,dU,dA),-1)
        return value,grad,derivative
    E=[mat([[1,0],[0,0]]),mat([[0,1],[1,0]]),mat([[0,0],[0,1]])]
    for _ in range(3):
        _,G,d=calc(H)
        J=[[tr(mul(e,d(w))) for w in E] for e in E]
        z=mul(inverse(J),[[-tr(mul(G,e))] for e in E])
        for e,c in zip(E,z):
            H=plus(H,e,c[0])
        H=[[Q(round(x*10**18),10**18) for x in row] for row in H]
    val,G,_=calc(H)
    err=norm1(G)*tr(M)/s
    assert err<Q(1,10**13)
    return dict(Z=Z,s=s,H=H,upper=val,lower=val-err,gradient=G,
                interval=interval(val-err,val),gap=err)


def robust():
    s=[Q(1,2),Q(1),Q(2)]
    a,b,c=[(1+x)+1/(1+x) for x in s]
    A=(2*a+c)/3
    limit=(A-b)/(A+b)
    assert limit==Q(1,91)
    low,mid,high=a/(1+limit),b/(1-limit),c/(1+limit)
    slope=(high-low)/(s[2]-s[0])
    rate=mid/slope-s[1]
    assert low==slope*(s[0]+rate) and high==slope*(s[2]+rate)
    assert rate==Q(16,7) and 1/slope==Q(828,637)
    vals=[]
    for e in [Q(0),Q(1,100),Q(1,92)]:
        def f(x):
            return b/(1-e)-(2*a/(1+x/4)+c/(1+x/16))/(3*(1+e))
        lo,hi=bisect(f,0,1)
        vals.append(dict(relative_error=e,positive_lower=fmt(lo),root=interval(lo,hi)))
    # Exact response at the last calibration point, strength r=3/4.
    r=Q(3,4)
    x=Q(8,7)
    den=(6-4*r)*x-x*x-1
    assert den>0 and (2*r*r-3*r+2)*x*x+r*x==2
    full=2*((1-2*r)*x*x+(4*r+2)*x+1)/den
    assert full==Q(54,5)
    # In an equivalent scaling, A, P and the gradient are all rational.
    # Removing the only force lowers the realization degree from 3 to 1.
    A3=mat([[1,1,0],[0,1,-1],[0,1,1]])
    P3=mat([[1,0,0],[0,3,0],[0,0,"24/7"]])
    val,grad=geo(A3,P3)
    assert val==full and grad[2][2]==0 and grad[1][2]!=0
    e1=eye(3)[:1]
    impulse=mul(sym(mul(A3,P3)),T(e1))
    inverse(e1+mul(e1,A3)+mul(e1,A3,A3),False)
    inverse(T([e1[0],T(impulse)[0],T(mul(A3,impulse))[0]]),False)
    assert mul(A3,T(e1))==T(e1)
    return dict(params=s,reciprocals=[a,b,c],threshold=limit,comparison_rate=rate,
                comparison_mass_divided_by_signal=1/slope,robust=vals,
                degree_change=dict(A=A3,P=P3,impulse=impulse,gradient=grad),
                strength=r,optimal_hidden_variance=x,full_value=full)


def finite_time():
    # Test the null sigma <= 1/100. The observed centers may be any
    # numbers within 1/100000 of the stated nominal deviations, each
    # with a deterministic uncertainty of at most another 1/100000.
    q=Q(1,100)
    r=Q(1,100)
    e=Q(1,100)
    rows=[]
    for s in [Q(1,2),Q(1),Q(2)]:
        z=r*(1+s)/(1+(1+s)**2)
        # exp(1)>8/3 and all exponents are positive integers.
        decay=Q(3,8)**int(16*s)
        tail=(1+s)*q*decay/s
        target_tail=r*Q(3,8)**int(16*(1+s))
        allowance=Q(2,100000)+tail
        assert target_tail<Q(1,100000) and allowance<e*z
        rows.append(dict(s=s,z=z,tail=tail,target_tail=target_tail,
                         allowed_shift_and_error=Q(2,100000),combined=allowance,budget=e*z))
    lhs=(2*Q(13,6)/(1+q/4)+Q(10,3)/(1+q/16))/3
    rhs=Q(5,2)*(1+e)/(1-e)
    assert lhs>rhs
    return dict(rate_cap=q,strength=r,relative=e,time=16,readings=rows,lhs=lhs,rhs=rhs,margin=lhs-rhs)


def run():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    out=dict(complete_data=probes(),one_discount=single_matrix(),three_discounts=robust(),
             finite_time=finite_time())
    dump("exact",out)
    print({key:v["interval"] for key,v in out["complete_data"]["rows"].items()},
          out["one_discount"]["interval"],out["three_discounts"]["robust"],flush=True)


if __name__=="__main__":
    run()
