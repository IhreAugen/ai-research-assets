"""Polynomial identities and exact exclusion of spurious crossover roots."""
import sympy as s
from model import system,report,interpolate,hidden,slope,tangent

a,w,d,b,c,m,r,h,j,z,u,v,t,q,rho=s.symbols(
    'a w d b c m r h j z u v t q rho',positive=True)
tests=[]
def zero(name,x):
    assert s.cancel(x)==0, name
    tests.append(name)

x=(a,w,d)
P=(c+a)*(c+w)*(c+d)
A=sum(x)
for i,i0 in enumerate(x):
    zero('interpolation '+str(i+1), i0*(q+c)+v-A*c-c*c+s.cancel(P/(c+i0))-
         (v+a*w+a*d+w*d+i0*(q-A+i0)))
for i,k,l in [(a,w,d),(w,d,a),(d,a,w)]:
    y0=(i+b+m/(c+i))/rho
    y1=(k+b+m/(c+k))/rho
    dd=m/(P*rho)
    zero('slope '+str(l), (y1-y0)/(k-i)/dd+l-P/m+c)
    zero('intercept '+str(l),(k*y0-i*y1)/(k-i)/dd-l*(i+k)-b*P/m-c*(A+c))
zero('partial fractions',P/(c*(c+q))-(c+A-q+a*w*d/(q*c)
       -P.subs(c,-q)/(q*(c+q))))
R=v-A*c-c*c
zero('slope numerator',s.diff(P/R+P/(c*(c+q)),c)*(R*c*(c+q))**2-
     slope(x,(1,q,v),c))

# Trace computation in a general two-coordinate covariance frame
S=s.Matrix([[b,h],[h,c]])
J=s.Matrix([[0,j],[-j,0]])
g=s.Matrix([s.sqrt(r),0])
T=S-g*g.T
B=S+J
direct=r+(g.T*T.inv()*g)[0]+((J-g*g.T).T*T.inv()*(J-g*g.T)).trace()
trace=(T.inv()*(B.T*B+g*g.T)).trace()-B.trace()
zero('matrix trace',direct-trace)
k=(g.T*S.inv()*g)[0]
y=B*S.inv()*g
zero('rank one update',direct-(J.T*S.inv()*J).trace()-(y.dot(y)+k)/(1-k))
zero('resolvent',r/(g.T*(B+z*s.eye(2)).inv()*g)[0]-z-b-(j*j-h*h)/(z+c))

p=m/c
W=p/(1-u*u)
L=b-r-u*u*W
F=r+W+(r+(r-u*W)**2+c*W)/L
zero('two-mode quotient',direct.subs(h,u*j).subs(j,s.sqrt(c*W))-F)
D=(b-r)-(b-r+p)*u**2
K=(b+c)*(b+p)+r*(1-c-p-2*b)+2*r*r
zero('two-mode stationary equation',F.diff(u)*D**2+
     2*p*(r*(b-r+p)*u**2-K*u+r*(b-r)))
zero('weak slope',F.diff(r).subs({r:0,u:0})-(1+1/b+m/b**2))
zero('kernel slice',h*h/(b*b*d)+t**2*(1/c+1/b)+
     (2*h*t+(d-b)*t**2)/b**2-((h+d*t)**2/(b*b*d)+t*t/c))
zero('finite matrix slope', (F.subs({m:1,b:1,c:1,u:(t-1)/(t+1)})-
     2*((1-2*r)*t*t+(4*r+2)*t+1)/((6-4*r)*t-t*t-1)))

P1=P.subs(c,1)
b0,m0,rho0=hidden(x,(1/P1,P1-1,P1+A+1),c)
E=m0*(1/b0+1/c)
G=rho0*(1+1/b0+m0/b0**2)
V=a*d+a*w+w*d
Ec=s.factor(E.diff(c).subs(c,1))
Gc=s.factor(G.diff(c).subs(c,1))
zero('noiseless design',Ec-(6+4*A+V-a*w*d)/P1)
zero('first drift',Gc-(8+5*A+V)/P1)
sub={a:3*t,w:6*t,d:12*t}
Ecc=E.subs(sub).diff(c,2).subs({c:1,t:1})
Ect=Ec.subs(sub).diff(t).subs(t,1)
G0=Gc.subs(sub).subs(t,1)
zero('stiffness',Ecc-s.Rational(11593,8281))
zero('adjustment',G0/Ect+s.Rational(239,312))
zero('lost cost',G0**2/(2*Ecc)-s.Rational(57121,370976))

b0,m0=tangent(a,c)
f0=(z+1+1/(z+1))
zero('contact',(z+b0+m0/(c+z))/f0-1-
     (1-c)*(z-a)**2/((a+1)**2*(z+c)*((1+z)**2+1)))
# Criticality at fixed a,w and fixed readings
b1=b-(c-w)*t
m1=(c+a)*(c+w)*t
zero('infinite pole derivative',s.diff(m1*(1/c+1/b1),c)/t-
     (1-a*w/c**2+(a+w+2*c)/b1+m1/b1**2))

# Two equal maxima, at 0 and w. Remove nonzero factors, then eliminate w.
Y=a**2*(2+c+2*w)-2*c
Z=a*(w**2-2-2*c)-4*c
zero('two maxima',a*a*(z+c)*(z*z+2*z+2)-2*c*(z-a)**2-
     a*a*z*(z-w)**2-Y*z*z+a*Z*z)
X=s.cancel(system(a,w,c,r)[2]*(a+1)**4)
c0=a*(w*w-2)/(2*a+4)
T=s.cancel(Y.subs(c,c0)*(2*a+4)/a)
Q=s.cancel(X.subs(c,c0)*16*(a+2)**3/a)
A20=s.Poly(s.cancel(s.resultant(T,Q,w)/(512*(a+2)**6*(a*a+2*a+2)**2)),a)
assert A20.degree()==20
cf=[int(v) for v in A20.all_coeffs()]
assert sum(i*j<0 for i,j in zip(cf,cf[1:]))==3
bands=[(336,337),(772,773),(2238,2240)]
for l,k in bands:
    assert A20.eval(s.Rational(l,1000))*A20.eval(s.Rational(k,1000))<0
# The second interval forces w>6 and c>1. The third gives no positive w.
assert T.subs({a:s.Rational(772,1000),w:6})>0
assert s.Rational(772,1000)*(36-2)/(4+2*s.Rational(773,1000))>1
assert s.Rational(2238,1000)**2>2
report('identities',dict(checked=len(tests),names=tests,
    eliminant_descending=cf,positive_brackets_per_thousand=bands))
print(len(tests),'symbolic identities and three exact root brackets')
