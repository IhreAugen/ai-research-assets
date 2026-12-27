"""Finite symbolic checks for the renewal manuscript (SymPy only).

The identities below are local algebra checks. They do not replace the
compactness, positivity, convergence, or all-dimension arguments.
"""
import sympy as sy

a, h, w, y, k, d, v, u, f, e = sy.symbols("a h w y k d v u f e")
R = sy.Rational
count = 0


def check(expr, title):
    global count
    val = sy.factor(sy.cancel(expr))
    if val != 0:
        raise AssertionError(f"{title}: {val}")
    print("OK",title)
    count += 1


beta = (3-h)/(3*(1+h))
gamma = (1+1/h)**4
C = R(4,3)+16/(3*h**3)
t = sy.symbols("t")
kappa = (1 - 2*(t*t-1)/(3*t))/(1+4*(t*t-1)/3)
check((beta-2*k+(1+4*h/3)*k**2).subs({k:kappa,h:t*t-1}),
      "quadratic certificate root")
dval = (t-1)/(2*(t+1)*(2*t-1))
check(((1/h**2-(1+1/h)**2*k)/2).subs({k:kappa,h:t*t-1})-dval,
      "clipped-trial coefficient")
J = (4*h/3*(1/h**4-gamma*k**2)).subs({k:kappa,h:t*t-1})
check(4*dval**2+4*dval*(1+2/(t*t-1))-J-R(1,3),
      "interior cancellation in the clipped inequality")
check(R(2,3)-J-2*(t-1)*(2*t**3+2*t*t+t-1)/((t+1)**2*(2*t-1)**2),
      "clipped-trial positivity")
check((4*d**2+4*d*(1+2/h)-4/(3*h**3)).subs(d,1/(2*h**2))
      - R(1,3) - gamma*beta, "nonpositive beta continuation")
check((u**3*(u-v)-(u**4-v**4)/4)
      -(u-v)**2*(3*u**2+2*u*v+v**2)/4, "fourth moment coercivity")

# The substitution in the lower bound. Here U2, UF etc. are scalar
# inner products, and TU, TUF, TF are the Dirichlet pairings.
U2, UF, F2, TU, TUF, TF = sy.symbols("U2 UF F2 TU TUF TF")
l, r = 1/(2*h**2), -(1+1/h)**2/2
K2, UK = l*l*U2+2*l*r*UF+r*r*F2, l*U2+r*UF
TUK, TK = l*TU+r*TUF, l*l*TU+2*l*r*TUF+r*r*TF
gapD = 4*h*(1+U2)-3*TU
bound = R(4,3)+4/h**3+U2/3+gapD/(3*h**4)+4*(-K2-(1+2/h)*UK+TUK/h**2-TK)
check(bound - (C-gamma*(beta*U2-2*UF+F2+TF)), "reduced Dirichlet problem")

# Exact two-node internal ratio viewed as an artificial boundary.
p, s = sy.symbols("p s")
hpair = a*(s+1/s)
up, vp = s*v/a, s*u/a
sub = {v:a*a*p*(1-p)/u}
for sign in (1,-1):
    if sign==1:
        lhs=(1+up/p)*(1+vp/(1-p))
        rhs=s/a*(hpair+u/(1-p)+v/p)
    else:
        lhs=(1-vp/p)*(1-up/(1-p))
        rhs=s/a*(hpair-u/p-v/(1-p))
    check((lhs-rhs).subs(sub), f"two-phase ratio, sign {sign}")

# Endpoint insertion. Differentiate the external terms and two interior
# terms in epsilon with endpoints fixed at +/-1. Series are polynomial
# through the indicated order and require no floating-point operations.
def log1(z):
    return sum((-1)**(j-1)*z**j/sy.Integer(j) for j in range(1,7))


def inv1(z):
    return sum((-z)**j for j in range(7))


def flip(q):
    return q.subs({a:-a,y:-y},simultaneous=True)


vdrive = 2*a/h
ty = 1-a*y
ry = 1+a*y-(1-y**2)*(1+1/h**2)*a**2
L = log1(-a)-log1(a)
H = log1(vdrive*y)-log1(-vdrive)
Lleft = (-(1-y)/2*(L-2*a*inv1(-a))
         +(1-y)/2*(H+vdrive*(1+y)*inv1(vdrive*y)))
Cleft = (-(1-y)/2*(1+a)*(-L+2*a*inv1(a))
         +(1-y)/2*(-2*a*H+(a-1)*(H+vdrive*(1+y)*inv1(vdrive*y))))
full = ((ry-ty)*(log1(ry-1)-log1(ty-1))
        +ry*(Lleft+flip(Lleft))+Cleft+flip(Cleft))
dd = sy.Poly(full,a)
for j in range(4):
    check(dd.nth(j),f"insertion order {j}")
check(dd.nth(4) + gamma*beta*(1-y*y)**2,"insertion order four")
c5=2*(h+1)**3*(h*h-3*h+4)/(3*h**5)
check(dd.nth(5)-c5*y*(1-y*y)**2,"insertion order five")
check(dd.nth(6).subs({y:0,h:3})+R(64,3645),"symmetric insertion derivative")
check(c5.subs(h,3)-R(512,729),"critical coefficient")
check(sy.diff(-gamma*beta,h).subs(h,3)-R(64,243),"critical slope")

# Verify dual expansions locally at a=0 in the variable w=a*z.
# The exact two double roots supply the factor (w^2-a^2)^2.
B = log1(2*w/h)-4*w-2*w/h
mtrial = 1+w+(1+1/h**2)*w**2
ttrial = 1-w
A_over_a = -2/h*inv1(2*w/h) - 4 - 2/h
P_over_a = 2+h*(4+2/h)
dual = ((mtrial-ttrial)*(log1(mtrial-1)-log1(-w)+B)
        - A_over_a*w*(h+w) - P_over_a*w)
first = sy.Poly(log1(mtrial-1)-log1(-w)+1-ttrial*inv1(mtrial-1)+B,w)
for j in range(3):
    check(first.nth(j), f"stationarity of dual minimizer, order {j}")
dualseries = sy.Poly(dual,w)
for j in range(4):
    check(dualseries.nth(j), f"dual cancellation, order {j}")
check(dualseries.nth(4)+gamma*beta,"dual fourth coefficient")
check(dualseries.nth(5)-c5,"dual fifth coefficient")
qjump=(h+2*w)*(mtrial-ttrial)-2*w*(h+w)
check(sy.Poly(qjump,w).nth(2)-(h+1)**2/h,"dual jump coefficient")
check((R(4,243)*(1-y*y)*(8*y/3)**2).subs(y,-sy.sqrt(2)/2)
      -R(64,2187), "critical gain")

# Endpoint at which a phase collides with the left atom.
A0=sy.symbols("A0")
Ad=A0-2*a/(h+2*w)
Rz=-(w*w+h*w+a*a)/a
Bd=2/(h+2*w)+A0/a
obj=Ad*Rz-(1-w)*(v+1/v-2)


def deriv(f):
    return sy.diff(f,w)-sy.diff(f,v)*Bd*v*v/(1+v)


left=deriv(deriv(obj)).subs({w:-a,v:(1-a)/(1+a)})
bb=Bd.subs(w,-a)
compact=-8*a/(h-2*a)**2-2*(1-a)*bb/(1+a)-(1-a)**2*bb**2/2
check(left-compact,"second derivative of the local cost at the left atom")
valA=-2*sy.atanh(a)-2*a/(1-a*a)-sy.atanh(2*a/h)
qstar=compact.subs(A0,valA)/(8*a*a)
ray=sy.series(qstar.subs(h,3+8*a/3),a,0,3).removeO()
check(ray+R(448,10935)*a**2,"tangent coefficient")
check(-R(448,10935)+R(7,45)*R(64,243),"quadratic shift of threshold")
D1=2*(h**3+3*h-2)/(3*h**3)
check(first.nth(3)+2*D1,"cubic term in the minimizing reverse rate")
check(D1-(1+1/h**2)**2+(h+1)**2*(h**2-2*h+3)/(3*h**4),
      "nondegenerate moment equations")
cc,ss=sy.symbols("cc ss")
limit=R(256,243)*ss*ss*((-1+8*ss/3)*cc+8*ss*cc*cc)
check(limit.subs({cc:R(1,3),ss:R(1,8)})+R(4,2187),"endpoint gain")

# Constant continuation of Phi outside both endpoints. The endpoint
# third derivative uses only A0/a at a=0 and its zero first derivative.
for sign in (-1,1):
    we=sign*a
    pe=-2/(h+2*we)
    Bwe=A0/a-pe
    ve=(1+we)/(1-we)
    vel=-ve**2*Bwe/(1+ve)
    acc=-ve*(2+ve)*vel*Bwe/(1+ve)**2-ve**2*pe**2/(1+ve)
    d2out=(-2*pe**2*(h+2*we)-2*(pe+A0/a)-2*(ve-1)*Bwe
           +(1-we)*(vel*Bwe+(ve-1)*pe**2))
    d2inner=deriv(deriv(obj)).subs({w:we,v:ve})
    check(d2out-d2inner,f"curvature matches on side {sign}")
    d3out=(-6*pe**2-3*(vel*Bwe+(ve-1)*pe**2)
           +(1-we)*(acc*Bwe+2*vel*pe**2))
    d3out=d3out.subs(A0,a*(-4-2/h))
    check(d3out.subs(a,0),f"exterior cubic vanishes at zero drive {sign}")
    check(sign*sy.diff(d3out,a).subs(a,0)/6-4*(h**4+3)/(3*h**4),
          f"exterior cubic slope on side {sign}")
Ae=-4*(1+1/h)+4*w/h**2
Be=-4*w+2*w*w/h**2
ve=1+2*w+(3-1/h**2)*w**2
de=-Ae*w*(h+w)+(1-w)*(ve-1)*(log1(ve-1)+Be)-4*(1+h)*w
check(sy.Poly(de,w).nth(4)-(h**4+6*h**2-3)/(3*h**4),"exterior quartic")
check(2*(v+w)**2/(2+v-w)-4*v*w+2*w*w*(v-w)
      -2*(v-w)**2*(1-w)**2/(2+v-w),"exterior logarithmic mean")
check(R(27,8)*R(8,81)**2*R(1,8)*R(2,3)**2-R(4,2187),
      "endpoint secant bound")
print("Verified",count,"identities.")
