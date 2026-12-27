"""Identifiability from the scalar curvature of blind sampling entropy.
Exact arithmetic with SymPy. No microscopic entries are passed to the inverse.
No fitting or numerical derivatives are used.
"""
from itertools import combinations, permutations
import random
from time import perf_counter
import sympy as s
R=s.Rational
z=s.Symbol('z')

def chain(weights):
    n=len(weights)
    P=s.Matrix([[R(w,sum(row)) for w in row] for row in weights])
    assert P.shape==(n,n) and all(w>0 for w in P)
    return P

def stationary(P):
    n=P.rows
    t=P.T-s.eye(n)
    t[n-1,:]=s.ones(1,n)
    return t.inv()[:,n-1]

def scalar_oracle(P):
    """Forward model. Function returns one scalar sigma''(z) at a time."""
    n=P.rows
    F=s.diag(*stationary(P))*P
    D=F*P-F
    def curvature(t):
        a=0
        for i,j in combinations(range(n),2):
            x=F[i,j]+t*D[i,j]
            y=F[j,i]+t*D[j,i]
            a+=(x+y)*(D[i,j]/x-D[j,i]/y)**2
        return a
    return curvature

def recover_poles(n,data):
    """Rational interpolation with an exact, square linear system."""
    d=2*n*(n-1)
    assert len(data)==2*d
    # Thiele interpolation of 1/curvature, then invert.  For a nongeneric
    # zero denominator, use a new node order or the direct linear system.
    from sympy.external.gmpy import MPQ
    def asq(a):return MPQ(int(a.p),int(a.q))
    xs=[asq(v[0]) for v in data]
    ys=[1/asq(v[1]) for v in data]
    for k in range(2*d):
        for i in range(k+1,2*d):
            ys[i]=(xs[i]-xs[k])/(ys[i]-ys[k])
    def addmul(a,b,c):
        return [(a[i] if i<len(a) else 0)+(c*b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    a,b=[ys[-1]],[MPQ(1)]
    for k in range(2*d-2,-1,-1):
        a,b=addmul(addmul([MPQ(0)]+b,b,-xs[k]),a,ys[k]),a
    def conv(a):
        return s.Poly.from_list([R(int((v/divisor).numerator),int((v/divisor).denominator)) for v in a[::-1]],z)
    divisor=a[-1]
    numerator,denominator=conv(b),conv(a)
    assert all(numerator(t)==y*denominator(t) for t,y in data)
    factors=denominator.factor_list()[1]
    assert len(factors)==d//2 and all(k==2 and f.degree()==1 for f,k in factors)
    out=[]
    for f,_ in factors:
        t=-f.nth(0)/f.nth(1)
        v=denominator.exquo(s.Poly((z-t)**2,z))
        b=numerator(t)/v(t)
        c=(numerator.diff()(t)-b*v.diff()(t))/v(t)
        a=-b-t*c
        out.append((a,a+c,1-1/t))
    return out

def edges_from_records(records):
    """For n>=4, match exactly opposite pairs of stationary currents."""
    d={(a,b):ratio for a,b,ratio in records}
    assert len(d)==len(records)
    edges=[]
    for (a,b),r in d.items():
        if a<0:continue
        assert a>0
        t=d[-a,-b]
        f=(b-t*a)/(r-t)
        y=f-a
        assert min(f,y)>0
        edges.append((a,f,y,r*f,t*y))
    return sorted(edges)

def orient(n,edges):
    """Recover unsigned vertex stars, then impose compatible orientations."""
    stars=[]
    for indices in combinations(range(len(edges)),n-1):
        for mask in range(1<<(n-2)):
            signs=[1]+[1-2*((mask>>j)&1) for j in range(n-2)]
            if sum(edges[i][0]*a for i,a in zip(indices,signs))==0:
                stars.append(dict(zip(indices,signs)))
    assert len(stars)==n
    for i in range(1,n):
        w,=stars[0].keys() & stars[i].keys()
        if stars[i][w]==stars[0][w]:
            stars[i]={k:-v for k,v in stars[i].items()}
    F,G=s.zeros(n),s.zeros(n)
    for i,j in combinations(range(n),2):
        w,=stars[i].keys() & stars[j].keys()
        assert stars[i][w]==-stars[j][w]
        if stars[i][w]<0:i,j=j,i
        _,F[i,j],F[j,i],G[i,j],G[j,i]=edges[w]
    return F,G

def lift(F,G,strict=True):
    n=F.rows
    one=s.ones(n,1)
    C=F-s.diag(*(F*one))
    if C.T*one!=s.zeros(n,1):return
    E=G-s.diag(*(G*one))-2*C
    R0=s.ones(n,n)/n
    A=(C+R0).inv()-R0
    H=A*E*A
    def pair(i,j):return H[i,i]+H[j,j]-H[i,j]-H[j,i]
    pi=[]
    for i in range(n):
        j,k=(i+1)%n,(i+2)%n
        v=(pair(i,j)+pair(i,k)-pair(j,k))/2
        if v<=0:return
        pi.append(1/v)
    if sum(pi)!=1:return
    D=s.diag(*pi)
    P=s.eye(n)+D.inv()*C
    if any(p<=0 for p in P) or D*P**2!=D+E+2*C:return
    return P

def solve3(records):
    pos=sorted((r for r in records if r[0]>0),key=lambda q:q[2])
    neg=sorted((r for r in records if r[0]<0),key=lambda q:q[2])
    assert len(pos)==len(neg)==3
    answers=[]
    for paired in permutations(neg):
        F,G=s.zeros(3),s.zeros(3)
        for i,((a,b,r),(aa,bb,t)) in enumerate(zip(pos,paired)):
            assert a==-aa and b==-bb
            j=(i+1)%3
            f=(b-t*a)/(r-t)
            F[i,j],F[j,i],G[i,j],G[j,i]=f,f-a,r*f,t*(f-a)
        if any(x<0 for x in F) or any(x<0 for x in G):continue
        P=lift(F,G)
        if P is not None:answers.append(P)
    return answers

def reconstruct(n,data):
    records=recover_poles(n,data)
    if n==3:return solve3(records)
    return [lift(*orient(n,edges_from_records(records)))]

def equivalent(P,Q):
    n=P.rows
    D=s.diag(*stationary(P))
    W=D.inv()*P.T*D
    for p in permutations(range(n)):
        if P.extract(p,p)==Q:return ('direct',p)
        if W.extract(p,p)==Q:return ('reversed',p)
    return None

WEIGHTS={3:[[2,7,5],[11,3,9],[4,1,8]],
         4:[[7,6,11,2],[4,13,3,1],[2,9,7,5],[3,5,1,8]],
         5:[[3,7,5,1,9],[8,3,4,10,1],[1,6,9,8,2],[8,11,5,1,2],[4,3,11,10,7]]}

def experiment(n):
    P=chain(WEIGHTS[n])
    f=scalar_oracle(P)
    count=4*n*(n-1)
    data=[(R(i,count+1),f(R(i,count+1))) for i in range(1,count+1)]
    start=perf_counter()
    answers=reconstruct(n,data)
    print('states',n,'scalar curvature values',len(data),'answers',len(answers))
    for Q in answers:
        check=equivalent(P,Q)
        print('equivalence',check)
        print('recovered',Q)
        if n>=4:assert check
    assert any(equivalent(P,Q) for Q in answers)
    print('elapsed (s)',round(perf_counter()-start,3),flush=True)

if __name__=='__main__':
    for n in (3,4,5):experiment(n)
