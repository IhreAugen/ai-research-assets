"""Exact derivative, normalization, asymptotic and transport checks."""
import sympy as s
from tables import record
u,b,v,t,h,T,p=s.symbols("u b v t h T p",positive=True)
r=s.Rational
pi=s.pi
checks={}
def eq(name,a,c):
    assert name not in checks
    residual=s.simplify(s.expand(a-c))
    assert residual==0,(name,residual)
    checks[name]=s.sstr(c)

def series(name,f,z,order,expected):
    eq(name,f.series(z,0,order).removeO(),expected)
y=s.sqrt(1+b)
theta=s.asin(b/(b+2))
k=((b*b/4-1)*theta+b*y/2)/b**2
m=((b+4)*theta-4*(y-1))/b
series('k at zero',k,b,5,r(1,2)-b/12+b**2/16-23*b**3/480+29*b**4/768)
series('m at zero',m,b,5,b**2/12-7*b**3/96+9*b**4/160)
for f,n,e in ((k,"k",pi/8+2*h**3/3-pi*h**4/2+7*h**5/5),
              (m,"m",pi/2-6*h+(4+2*pi)*h**2-25*h**3/3+301*h**5/60)):
    series(n+' at infinity',f.subs(theta,pi/2-2*s.atan(1/y)).subs(b,h**-2),h,6,e)
ang=2*s.atan(u)-pi/2
B=u*u-1
D=u-1/u-2*ang
N=(u-1)**4/(u*(u**2+1))
eq('angle',s.diff(ang,u)/(2*u),1/(u*(u*u+1)))
eq('D derivative',D.diff(u),B**2/(u*u*(u*u+1)))
eq('likelihood ratio',s.factor(N.diff(u)/D.diff(u)),B/(B+2))
def ys(f):
    return f.subs(theta,ang).subs(b,B)
eq('K critical',s.factor(-B**3*ys(k).diff(u)/(2*u)),D)
eq('M critical',s.factor(B**2*ys(m).diff(u)/(2*u)),N+2*D)
eq('N reduction',N,(B**2+8*B+8)/(u*(B+2))-4)
j=s.symbols("j",integer=True,positive=True)
eq('H recurrence',2*(b**j*y).diff(b),(2*j+1)*b**j/y+2*j*b**(j-1)/y)
eq('R recurrence',b**j/(y*(b+2)),b**(j-1)/y-2*b**(j-1)/(y*(b+2)))
# Conditional angular average on two complex lines. With w=M sin(x), M=1+b/2,
# both integrands are polynomials in sin(x) after the Jacobian.
x=s.symbols("x",real=True)
d=b/2
M=1+d
w=M*s.sin(x)
eq('kinetic integrand',(d+w)*(M-w),
   d*M+M*s.sin(x)-M**2*s.sin(x)**2)
eq('kinetic integral',2*d*M*theta-M**2*(theta-(d/M)*(y/M)),b**2*k)
eq('energy integral',2*(M+1)*theta-4*(y-1),b*m)
# Geometry identities in the canonical metric.
F=s.sqrt(1+t*s.exp(2*x))
eq('curvature primitive',((F+1/F-2)/4).diff(x),s.sqrt(F).diff(x)**2)
eq('scale derivative',s.factor(x*0+(u**2-1)*s.diff(u+1/u-2,u)/(2*u*(u+1/u-2))),
   (u+1)**2/(2*u**2))
c=s.symbols("c",positive=True)
A=2*p/(p+1)
a=v**2/(2*pi*p)
poly=(p-1)*v**2*t/(4*(p+1))-pi*(p-1)*t*t*p/(4*(p+1))
eq('small speed critical',poly.diff(t).subs(t,a),0)
eq('small speed coefficient',poly.subs(t,a),(p-1)*v**4/(16*pi*p*(p+1)))
corr=(p-1)*(v*v*t**r(-3,2)/(3*p)-3*pi/s.sqrt(t))
ac=v**2/(3*pi*p)
eq('large speed critical',corr.diff(t).subs(t,ac),0)
eq('large speed correction',corr.subs(t,ac),-2*pi*(p-1)*s.sqrt(3*pi*p)/v)
# Clock with normalization Z. I,D unnormalized costs with Taylor series to order 2.
I,E,U,V,W=s.symbols("I E U V W")
Z=1+c-c*c
series('compensated clock',Z*(I-c*U+c*c*V)+(E+c*U+c*c*W)/Z,c,3,
       I+E+c*(I-E)+c*c*(-I+2*E-2*U+V+W))
a0,a1,q,J,J2,aj,ak,gg,gh=s.symbols('a a1 q J J2 aj ak gg gh')
terms=h*(q+2*h*aj+h*h*(J2+2*ak))/(1+h*a0+h*h*a1)+(h*h*gg+2*h**3*gh)/(4*(1+h*a0+h*h*a1))
series('joint rate order six',terms,h,4,h*q+h*h*(2*aj-q*a0+gg/4)
       +h**3*(J2+2*ak-2*aj*a0+q*(a0**2-a1)+gh/2-gg*a0/4))
eq('sixth coefficient',q*a0**2-J2-a0**2*(q-c)/4,a0**2*(3*q+c)/4-J2)
eq('normalization of current',v*v*c*c+((J-v*c*F*q)**2/F+v*v*c*c*(1-q*q)*F),
   J*J/F-2*v*c*q*J+v*v*c*c*(1+F))
# Anisotropic transport and conformal scales. Patches live on t>=0.
s0=s.exp(t)/u
L=u*s0*s0
eq('transverse factor',s0/s.sqrt(L*s0),s.exp(-t/2))
eq('longitudinal factor',L/(s0*v*s.sqrt(L*s0)),u*s.exp(-t/2)/v)
eq('extension ratio',(1+r(1,4))/(1-r(1,4)),r(5,3))
eq('patch unit mass',s.integrate((x-1)**2*(2-x)**2,(x,1,2))*
   s.integrate((1-x*x)**2,(x,-1,1)),r(8,225))
eq('zero mean row',(1+(p-1)*pi/4)/p,pi/4+(1-pi/4)/p)
eq('low spectral floor',s.factor((p*(p-1))**2/(8*pi*p*p*(p-1))/ (2*p*(p+1))),
   (p-1)/(16*pi*p*(p+1)))
record('identities',{'count':len(checks),'residuals':'all vanish identically',
                     'right_sides':checks})
print("Symbolic identities:",len(checks))
