"""Independent coefficient, coordinate, and resolvent checks by exact arithmetic."""
import json
import sympy as S
from comparison import read_poly, SCALE, BASE
from witness import witness
from search import laplace
from collections import defaultdict

def main():
    passed=[]
    def check(z,label):
        if isinstance(z,S.MatrixBase):assert all(S.simplify(w)==0 for w in z),label
        else:assert S.simplify(z)==0,label
        passed.append(label)
    x,y,z,h,t,u,v,k,l=S.symbols("x y z h t u v k l")
    T=S.symbols("T",positive=True)
    H=2*(x-1+S.exp(-x))/x**2
    check(S.series(H,x,0,5).removeO()-(1-x/3+x*x/12-x**3/60+x**4/360),"kernel")
    check(S.diff(x-2+(x+2)*S.exp(-x),x)-(1-(1+x)*S.exp(-x)),"coercivity")
    check(S.residue(S.exp(z)/z**2/(k+z/T),z,0)+S.exp(-T*k)/(T*k*k)
          -T*H.subs(x,T*k)/2,"Laplace weight")
    check(S.integrate((1-t)*S.exp(-t*T),(t,0,1))-H.subs(x,T)/2,"covariance")
    check((h*h-k*h/3+k*k/12).subs(h,(k-l)/6)-k*k/18-l*l/36,"short coefficient")
    check((1-h*T+h*h*T*T+T*k/6*(1-2*h*T)+k*k*T*T/12)-
          (1+T*(k/6-h)+T*T*(h*h-k*h/3+k*k/12)),"local variation")
    f=(x+1)/(x-1)
    check(f*(f**4-1)-8*x*(x**4-1)/(x-1)**6,"elliptic lift")
    check(f.subs(x,f)-x,"involution")
    check(S.diff(f,x)*(x-1)**3/(2*S.sqrt(2))-(1-x)/S.sqrt(2),"Hodge lift")
    for sign in (1,-1):
        r=1+sign*S.sqrt(2)
        check(f.subs(x,r)-r,"fixed x "+str(sign))
        check(2*S.sqrt(2)/(r-1)**3-sign,"sheet sign "+str(sign))
    for a,b in [(0,-1),(-1,-1),(S.I,0),(-S.I,0)]:
        check((x+f).subs(x,a)-b,"torsion "+str(a))
    check((1+S.sqrt(2))**2*(3-2*S.sqrt(2))-1,"cross ratio")
    check(S.Rational(1,3)/S.sqrt(2)/4-1/(12*S.sqrt(2)),"pole response")
    # One monomial in each of the three distance variables. Check the
    # product rule independently by ambient differentiation in R^3 at
    # one point for several monomials, then compare the two expansions as integer maps.
    a,b,c=S.symbols("a b c", positive=True)
    p=S.Matrix([a,b,c])
    rj=[S.sqrt(1-q*q) for q in p]
    def lap(P):
        return (2*sum(q*P.diff(q) for q in p)
                -sum((int(i==j)-p[i]*p[j])*P.diff(p[i],p[j]) for i in range(3) for j in range(3)))
    for ijk in [(1,0,0),(0,0,1),(1,1,1),(2,1,2),(2,0,3),(3,1,0)]:
        poly=sum(S.prod(R**d for R,d in zip(rj,e)) for e in set((ijk,(ijk[1],ijk[0],ijk[2]))))
        lhs=S.prod(rj)*lap(c*poly)/c
        rhs=sum(co*S.prod(R**d for R,d in zip(rj,e)) for e,co in laplace(ijk))
        check(S.expand(lhs-rhs).subs({a:S.Rational(2,7),b:S.Rational(3,7),c:S.Rational(6,7)}),
              "ambient operator "+str(ijk))
    P,Q=read_poly(BASE/"ansatz.csv")
    alt=defaultdict(int)
    for i,j,m,n,d in witness():
        assert d==SCALE and n==P[i,j,m]
        for power,h0 in laplace((i,j,m)):alt[power]+=n*h0
    assert alt==Q and len(P)==290 and len(Q)==521
    passed.append("integer coefficient maps")
    s,t=S.symbols("s t",positive=True)
    norm=S.sqrt(1+s**2*(1+t*t))
    n=S.Matrix([1,s,s*t])/norm
    jac=n.jacobian([s,t])
    g=jac.T*jac
    inv=norm**2*S.Matrix([[1+s*s,-t/s],[-t/s,(1+t*t)/s**2]])
    check(g*inv-S.eye(2),"sphere inverse metric")
    check(g.det()-s**2/norm**6,"sphere area")
    check(S.prod(1-u0**2 for u0 in n)-s**2*(1+t*t)*(1+s*s)*(1+s*s*t*t)/norm**6,
          "pulled back density")
    check(1-S.Rational(18,64)-S.Rational(46,64),"real part estimate")
    assert S.Rational(81,64)*S.Rational(145,46)<4
    passed.append("ellipse radii")
    # Noncommuting two-site perturbation. Exact scalars and vector sources.
    for z0 in (1,S.I+1,-2+S.I,S.I/3):
        A=S.Matrix([[1,-1],[-1,1]])
        M=S.diag(S.Rational(4,3),S.Rational(2,3))
        D=S.diag(S.Rational(-1,4),S.Rational(1,4))
        v=S.Matrix([[0,1],[0,-1]])
        e=S.Matrix([[1,0],[1,0]])
        for moving in (0,1):
            b0=v+e-moving*M*e
            B=(A+z0*M).inv()
            C=(A+z0*(M+D)).inv()
            U=B*b0
            h1=D*(moving*e+z0*U)
            src=b0-moving*D*e
            m=(src.T*C*src-b0.T*U+2*moving*e.T*D*U+
               z0*U.T*D*U-h1.T*C*h1).trace()
            check(m,"resolvent "+str(z0)+" "+str(moving))
    inv=(1-t)**2/(1+t)**2
    check((inv-1)/(inv+1)+2*t/(1+t*t),"stereographic branch coordinate")
    (BASE/"symbolic.json").write_text(json.dumps(dict(count=len(passed),labels=passed),
                                      indent=2)+"\n",encoding="utf8",newline="\n")
    print("Exact checks",len(passed))

if __name__=="__main__":main()
