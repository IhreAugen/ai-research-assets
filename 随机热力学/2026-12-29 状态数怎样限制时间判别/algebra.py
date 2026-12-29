"""Symbolic checks for the short-record coefficient and directed four-site optimum."""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
import json
import sympy as s
from flint import arb as A,ctx
ctx.prec=300

def exact(expr,key):
    assert s.cancel(expr)==0,key
    ids.append(key)
ids=[]

def identities():
    z,u,p,r,y,v=s.symbols('z u p r y v')
    # Treat y=tanh(v) in the total derivative.
    d=y+v*(1-y**2)
    Dz=lambda f:(s.diff(f,v)+(1-y**2)*s.diff(f,y))/(2*d)
    up=Dz(y)
    curvature=-Dz(up)
    exact(curvature-(1-y**2)/(2*d**3),'curvature')
    exact(up/(2*curvature)-d**2/2,'cost scale')
    exact(up**2/(24*curvature)-(1-y**2)*d/48,'coefficient')
    H=2*y*s.atanh(y)
    exact(s.diff(H,y,2)-4/(1-y**2)**2,'cell curvature')
    # The interval midrank is the L2 projection of 2q-1.
    q=s.Symbol('q')
    exact(s.integrate((2*q-1-(2*p+r-1))**2,(q,p,p+r))-r**3/3,'midrank within-bin loss')
    exact(s.integrate((2*q-1)**2,(q,0,1))-s.Rational(1,3),'rank reference')
    p=(1-z)/2+u
    r=(1-z)/2-u
    a=[1-p,p,z,r,1-r,1]
    R=[-p/2,(1-p+z/(1-r))/2,-(p/(1-r)+r/(1-p))/2,
       (1-r+z/(1-p))/2,-r/2,0]
    exact(sum(a)-(3+z),'normalization')
    exact(sum(h*w for h,w in zip(a,R)),'zero rank mean')
    for i in range(4):
        exact(sum(t*((f==i)-(g==i)) for (f,g),t in zip(E,a)),f'circulation {i}')
    G=3*sum(w*q**2 for w,q in zip(a,R))/(3+z)
    G0=3*(1-z)*(5*z**3+11*z**2+15*z+1)/(8*(1+z)**2*(3+z))
    P=17*z**4+44*z**3+46*z**2+4*z+1-4*(1+z)**2*u**2
    loss=3*u**2*P/(2*(1+z)**2*(3+z)*((1+z)**2-4*u**2))
    exact(G0-G-loss,'asymmetry loss')
    exact(P.subs(u,(1-z)/2)-4*z*(4*z**3+11*z**2+12*z+1),'numerator lower bound')
    poly=5*z**5+45*z**4+86*z**3+86*z**2+69*z-35
    exact(s.diff(G0,z)+3*poly/(8*(1+z)**3*(3+z)**2),'symmetry derivative')
    assert s.Poly(poly,z).count_roots(0,1)==1
    exact(G0.subs(z,0)-s.Rational(1,8),'five edges, two equal branches')
    border=3*z*(1-z**2)/(2*(3+z))
    exact(G.subs(u,-(1-z)/2)-border,'five-edge boundary minus')
    exact(G.subs(u,(1-z)/2)-border,'five-edge boundary plus')
    exact(s.diff(border,z)+3*(2*z**3+9*z**2-3)/(2*(z+3)**2),'cubic on boundary')
    assert border.subs(z,s.Rational(1,2))>s.Rational(1,8)
    exact(G0.subs(z,1),'cycle')
    l,h=0,1
    for _ in range(224):
        q=(l+h)*s.Rational(1,2)
        if poly.subs(z,q)>0:
            h=q
        else:
            l=q
    assert poly.subs(z,l)<0<poly.subs(z,h)
    t=A(str(l)).union(A(str(h)))
    eta=3*(1-t)*(5*t**3+11*t**2+15*t+1)/(8*(1+t)**2*(3+t))
    assert A('.31257734732212246620')<eta<A('.31257734732212246621')
    return [str(l),str(h)], [str(eta.lower().fmpq()),str(eta.upper().fmpq())]

E=[(0,1),(0,2),(1,2),(1,3),(2,3),(3,0)]
def enum():
    # Positive circulations on four used vertices can be completed to a
    # tournament with every vertex having both signs. Verify the isomorphism.
    U=list(combinations(range(4),2))
    all4={frozenset((s[i],s[j]) for i,j in E) for s in permutations(range(4))}
    ok=[]
    for bits in product(range(2),repeat=6):
        t=frozenset((i,j) if b else (j,i) for b,(i,j) in zip(bits,U))
        if all(0<sum(i==v for i,j in t)<3 for v in range(4)):
            ok.append(t)
    assert set(ok)==all4 and len(ok)==24
    return len(ok)

def orders():
    # Independent finite checks of signs away from the symmetric optimum.
    cases=[]
    for p,r in [(Q(1,5),Q(1,3)),(Q(1,3),Q(1,3)),(Q(1,100),Q(7,8))]:
        z=1-p-r
        a=[1-p,p,z,r,1-r,Q(1)]
        lists=[[j for j,e in enumerate(E) if e[k]==v] for v in range(4) for k in (0,1)]
        assert sorted(map(len,lists))==[1,1,1,1,2,2,2,2]
        signs=set()
        best=Q(0)
        for perm in permutations(range(6)):
            rank=[Q(0)]*6
            comp=[]
            for L in lists:
                if len(L)==1:
                    continue
                i,j=L
                sign=1 if perm[i]>perm[j] else -1
                comp.append(sign)
                rank[i]+=sign*a[j]/(a[i]+a[j])/2
                rank[j]-=sign*a[i]/(a[i]+a[j])/2
            assert sum(w*b for w,b in zip(a,rank))==0
            val=3*sum(w*b*b for w,b in zip(a,rank))/sum(a)
            if val>best:
                best=val
                signs.clear()
            if val==best:
                signs.add(tuple(comp))
        expected=3*((1-p)*p**2+p*(1-p+z/(1-r))**2+z*(p/(1-r)+r/(1-p))**2+
                    r*(1-r+z/(1-p))**2+(1-r)*r**2)/(4*(3+z))
        assert best==expected and len(signs)==2
        cases.append(dict(p=str(p),r=str(r),best=str(best),comparisons=sorted(signs)))
    return cases
def main():
    z,eta=identities()
    passed=enum()
    tests=orders()
    odd=[]
    for k in range(1,101):
        R=[Q(2*i+1-k,k) for i in range(k)]
        co=3*sum(t*t for t in R)/k
        assert co==1-Q(1,k*k)
        assert set(R).isdisjoint({Q(2*i-k,k+1) for i in range(k+1)})
        odd.append(dict(N=2*k+1,eta=str(co)))
    results=dict(identities=ids,z=z,eta4=eta,orientations=64,admissible=passed,
                 orders_per_interior_point=720,order_tests=tests,odd=odd)
    with open('algebra.json','w',encoding='utf8',newline='\n') as f:
        json.dump(results,f,indent=1)
        f.write('\n')
    print(len(ids),'identities,',passed,'of 64 tournaments,',len(tests)*720,'orders,',len(odd),'odd sizes')
if __name__=='__main__':
    main()
