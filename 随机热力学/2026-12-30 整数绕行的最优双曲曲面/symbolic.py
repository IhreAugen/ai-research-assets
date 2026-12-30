"""Independent algebraic identities. Variables q=tan(y), z=half-neck angle."""
import sympy as s
from scalar import table

y,q,u,z,x,k,tau,w,h,d,p,r,a,b,mu,m,t,v,f=s.symbols(
    'y q u z x k tau w h d p r a b mu m t v f', positive=True)
rows=[]
def check(name,expression):
    val=s.simplify(expression)
    if val!=0:
        val=s.simplify(s.cancel(val.rewrite(s.exp)))
    assert val==0,(name,val)
    rows.append([name,'exact',0])

def diff_t(expr):
    return (expr.diff(y)+expr.diff(q)*(1+q*q))/2
P=4*y*q
X=q+y*(1+q*q)
Phi=4*y*X-P
check("Legendre saddle",diff_t(P)-2*X)
check("Legendre slope",diff_t(Phi)/diff_t(X)-4*y)
check("F derivative",diff_t(Phi/X**2)/diff_t(X)*X**3-2*(P-2*y*X))
check("H derivative",diff_t(Phi/X)/diff_t(X)-P/X**2)
check("H curvature numerator",(2*P*diff_t(diff_t(P))-diff_t(P)**2)/
      (4*(1+q*q)**2)-4*y*y*q*q/(1+q*q)+(y-q/(1+q*q))**2)
check("weak winding series",s.series((Phi/X**2-1+X**2/12).subs(q,s.tan(y)),y,0,4).removeO())
C=s.cos(t*(u-s.Rational(1,2)))/s.cos(t/2)
check("shore value",C.subs(u,0)-1)
check("interval equation",C.diff(u,2)+t*t*C)
check("interval mass",s.integrate(C**2,(u,0,1))*t-s.tan(t/2)-(t/2)/s.cos(t/2)**2)
check("endpoint form",(C*C.diff(u)).subs(u,1)-(C*C.diff(u)).subs(u,0)+2*t*s.tan(t/2))
J=(p*s.sin(t*(1-u))+r*s.sin(t*u))/s.sin(t)
check("two endpoints",-(J*J.diff(u)).subs(u,1)+(J*J.diff(u)).subs(u,0)
      -t*s.tan(t/2)*(p*p+r*r)+t*(p-r)**2/s.sin(t))
check("two logarithmic contributions",(J**2).diff(u).subs(u,0)-(J**2).diff(u).subs(u,1)
      -2*t*s.tan(t/2)*(p*p+r*r)+2*t*(p-r)**2/s.sin(t))
check("weak mass integral",s.diff(w*(s.log(u+h)+h/(u+h)),u)-w*u/(u+h)**2)
A0=2*(s.sqrt(1+x**2)-1)
Cfix=s.sqrt(1+A0*u*(1-u))
check("uniform flux equation",Cfix.diff(u,2)*Cfix**3+x**2)
check("uniform flux first integral",Cfix.diff(u)**2-x**2/Cfix**2+A0)
check("integral of inverse density",s.diff(1/x*s.atanh(A0*(u-s.Rational(1,2))/x),u)-Cfix**(-2))
check("uniform slope",s.diff(2*x*s.asinh(x)-A0,x)-2*s.asinh(x))
check("retained log gain",(mu**2/(4*s.pi**2)*2*s.pi-mu/(2*s.pi)*2*mu)
      +mu**2/(2*s.pi))
check("pressure optimum",(2*v*t-t*(t-1)).subs(t,v+s.Rational(1,2))-(v+s.Rational(1,2))**2)
check("pressure linear contact",2*v*t-t*(t-1)-v*(v+1)+(t-v-s.Rational(1,2))**2-s.Rational(1,4))
check("orthogonal rounding loss",(p+x*a)**2+(r+x*b)**2-((p+x*a)*a+(r+x*b)*b)**2/(a*a+b*b)
      -(p*b-r*a)**2/(a*a+b*b))
check("two periods",(1-d)**2+d**2-(s.Rational(1,2)+2*(d-s.Rational(1,2))**2))
check("endpoint angle normalization",(2*s.pi*x)**2*(2*t*x/mu-a/(2*s.pi*mu))/(2*s.pi*x**2/mu)
      -4*s.pi*t*x+a)
def operator(V):
    return -V.diff(z,2)+k*(k+1)*V/s.sin(z)**2
for exponent in (k+1,-k):
    V=s.sin(z)**exponent
    check("sine eigenfunction "+str(exponent),s.trigsimp(operator(V)/V-exponent**2))
B=s.Function("B")(z)
check("weighted derivative",s.simplify((operator(z**(-k)*B)-tau**2*z**(-k)*B)/z**k
      +(z**(-2*k)*B.diff(z)).diff(z)-z**(-2*k)*(k*(k+1)*(s.sin(z)**(-2)-z**(-2))-tau**2)*B))
check("limiting cusp solution",s.diff(z**(-k),z,2)-k*(k+1)*z**(-k-2))

# Substitute V=sin(z)^(k+1) H(cos(z)^2) after factoring the eigenfunction.
A=(1+k+tau)/2
B0=(1+k-tau)/2
a1=k+1
X0=s.cos(z)**2
check("Gauss 2F1 second derivative",X0.diff(z)**2-4*X0*(1-X0))
check("Gauss 2F1 first derivative",s.trigsimp(X0.diff(z,2)+2*a1*s.cot(z)*X0.diff(z)
     -4*(s.Rational(1,2)-(A+B0+1)*X0)))
check("Gauss 2F1 potential",a1**2-tau**2-4*A*B0)
check("resonant parameter",s.Rational(1,2)-A-B0+(k+s.Rational(1,2)))
check("resonant derivative",s.Rational(3,2)-(A+1)-(B0+1)+(k+s.Rational(3,2)))
table("identities",["check","type","residual"],rows)
