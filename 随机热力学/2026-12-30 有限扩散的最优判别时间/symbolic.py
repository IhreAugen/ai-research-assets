"""Algebraic identities behind the continuum and the audits."""
import sympy as s
from grid import table

x,v,d,a,h,t,k,y,z,lam=s.symbols('x v d a h t k y z lam',positive=True,real=True)
C,S,T=s.cosh,s.sinh,s.tanh
f=s.Function("F")(x)
g=C(v*x)
p=(1+T(v*x))/2
O=lam*s.exp(-v*x)/2
u=s.exp(2*v*x)
rows=[]

def check(name,expr):
    b=s.cancel(expr.rewrite(s.exp))
    assert b==0 or s.simplify(b)==0,(name,b)
    rows.append(dict(identity=name,status="exact"))
def A(u):
    return (v*v*u-s.diff(u,x,2))/2
check("terminal",O/g-lam/(1+u))
check("odds",p/(1-p)-u)
check("harmonic",A(g))
check("Doob_transform",A(f*g)+g*(s.diff(f,x,2)/2+v*T(v*x)*s.diff(f,x)))
check("displacement_particular",A(x*S(v*x))+v*g)
H=lam/(1+u)+d*x*T(v*x)/v
check("derivative",s.diff(H,x)-(d*(2*v*x+S(2*v*x))-lam*v**2)/(2*v*g**2))
check("flux_mode_zero",s.diff((2*v*x+S(2*v*x))/(2*v),x)-2*g*g)
check("resolvent_jump",s.diff(s.exp(-k*x)/k,x).subs(x,0)+1)
check("constant_equation",A(g*(a*lam)-d*x*S(v*x)/v)-d*g)
check("posterior_chord_left",g*(p.subs(x,y+h)-p)/
      ((p.subs(x,y+h)-p.subs(x,y))*g.subs(x,y))-S(v*(y+h-x))/S(v*h))
check("posterior_chord_right",g*(p-p.subs(x,y))/
      ((p.subs(x,y+h)-p.subs(x,y))*g.subs(x,y+h))-S(v*(x-y))/S(v*h))
check("exit_sign",g.subs(x,x+h)+g.subs(x,x-h)-2*C(v*h)*g)
check("shifted_gaussian",-(x+v*t)**2/(2*t)+v*x+v**2*t/2+x*x/(2*t))
M=C(a/2)/C(k*a)
w=T(a/2)/2-k*T(k*a)
check("ratio_slope",s.diff(M,a)-M*w)
check("ratio_curvature",s.diff(M,a,2)-M*(w*w+(1-T(a/2)**2)/4-k**2*(1-T(k*a)**2)))
check("clock_scaling",s.diff(a*T(a/2)/32,a)-((a+S(a))/(64*C(a/2)**2)))
check("killed_exit",A(C(k*x))-(v**2-k**2)*C(k*x)/2)
check("elapsed_mean",s.diff(C(v*h)/C(h*s.sqrt(v*v+2*t)),t).subs(t,0)+h*T(v*h)/v)
check("Fourier_heat",s.diff(s.exp(-k*t),t)+k*s.exp(-k*t))
B=[s.binomial(3,j)*t**j*(1-t)**(3-j) for j in range(4)]
ctrl=s.symbols("B0:4")
a0,a1=[ctrl[j]-2*ctrl[j+1]+ctrl[j+2] for j in range(2)]
def bez(q):return sum(m*r for m,r in zip(q,B))
check("mass",sum(B)-1)
for j,b in enumerate(B):
    check("integral_"+str(j),s.integrate(b,(t,0,1))-s.Rational(1,4))
check("elevated_laplacian",s.diff(bez(ctrl),t,2)-6*bez([a0,(2*a0+a1)/3,(a0+2*a1)/3,a1]))
A0,A1,A2,A3=ctrl
l=[A0,(A0+A1)/2,(A0+2*A1+A2)/4,(A0+3*A1+3*A2+A3)/8]
r=[l[3],(A1+2*A2+A3)/4,(A2+A3)/2,A3]
check("left_half",bez(ctrl).subs(t,t/2)-bez(l))
check("right_half",bez(ctrl).subs(t,(1+t)/2)-bez(r))
check("Hermite_value_0",bez(ctrl).subs(t,0)-A0)
check("Hermite_derivative_0",s.diff(bez(ctrl),t).subs(t,0)-3*(A1-A0))
check("Hermite_derivative_1",s.diff(bez(ctrl),t).subs(t,1)-3*(A3-A2))
check("log_threshold",s.log(s.Rational(4,1))-s.log((1-s.Rational(1,5))/s.Rational(1,5)))
table("algebra.csv",rows)
print(len(rows),"symbolic checks")
