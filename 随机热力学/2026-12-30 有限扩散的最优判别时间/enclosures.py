"""Arb tables for the residual proof. No interval guarantee is needed for the solver."""
import math
import numpy as np
from flint import arb, ctx

ctx.prec=160
def as_ball(z):
    n,d=float(z).as_integer_ratio()
    return arb(n)/d

def centre(z,tol=2.e-12):
    a=float(z)
    assert math.isfinite(a) and abs(z-as_ball(a))<tol
    return a

def up(z):
    return centre(z)+3.e-12

def profile(y):
    terms=[(2*arb.pi()*m,arb(32-m)/16) for m in range(1,32)]
    val=[];der=[];err=[]
    for v in y:
        t=as_ball(v)
        val.append(1+sum(w*(a*t).cos() for a,w in terms))
        der.append(-sum(w*a*(a*t).sin() for a,w in terms))
    cub=[]
    for i,h in enumerate(np.diff(y)):
        s=as_ball(h)
        cub.append([centre(v) for v in (val[i], val[i]+s*der[i]/3,
                                       val[i+1]-s*der[i+1]/3, val[i+1])])
        # Enclose f'''' by its order-8 Taylor polynomial and global tail.
        c=as_ball(y[i])+s/2
        parts=[((a*c).cos(),(a*c).sin(),a,w) for a,w in terms]
        bound=0
        for d in range(9):
            bound+=abs(sum((si if d%2 else co)*w*a**(d+4)
                           for co,si,a,w in parts))*(s/2)**d/math.factorial(d)
        bound+=sum(w*a**13 for a,w in terms)*(s/2)**9/math.factorial(9)
        err.append(up(bound*s**4/384+arb("2e-12")))
    return np.array(cub),np.array(err)

def longitudinal(x,L):
    z=arb(L)/2000
    G=[];O=[];E=[]
    for lo,hi in zip(x[:-1],x[1:]):
        a=4*as_ball(lo);b=4*as_ball(hi);h=b-a
        g=a.cosh();p=b.cosh();o=z*(-a).exp();e=z*(-b).exp()
        G.append([centre(v) for v in (g,g+h*a.sinh()/3,p-h*b.sinh()/3,p)])
        O.append([centre(v) for v in (o,o-h*o/3,e+h*e/3,e)])
        E.append([up(m*h**4/384+arb("2e-12")) for m in (p,o)])
    return np.array(G),np.array(O),np.array(E)

def occupation(x,y):
    m=[arb(1)]+[arb(32-i)/16 for i in range(1,32)]
    k=[2*arb.pi()*i for i in range(32)]
    A=np.array([[centre((a*as_ball(t)).cos(),2.e-16) for a in k] for t in y])
    ix=[];mat=[];fxx=[];fyy=[]
    for a in range(32):
        for b in range(a+1):
            W=arb(7)/8*m[a]*m[b] if a else arb(1)
            R=(16+k[a]**2+k[b]**2).sqrt()
            ix.append((a,b,R,W/R))
    for t in x:
        T=as_ball(t)
        M=np.empty((32,32))
        X=arb(0);Y=arb(0)
        for a,b,R,L in ix:
            v=L*(-T*R).exp()
            M[a,b]=M[b,a]=centre(v,2.e-16)
            X+=v*R**2*(1 if a==b else 2)
            Y+=v*(k[a]**2 if a==b else k[a]**2+k[b]**2)
        # Roundoff allowance derived for two ordinary 32-term dot products.
        assert np.all(M>=0) and np.max(M)<=.5
        mat.append((A@M)@A.T)
        fxx.append(centre(X,1.e-8)+2.e-8); fyy.append(centre(Y,1.e-8)+2.e-8)
    z=np.array(mat)
    for i in range(3):
        q=np.moveaxis(z,i,0)
        z=np.moveaxis(np.maximum(q[1:],q[:-1]),0,i)
    h=np.diff(y)**2
    v=np.array(fxx[:-1])*np.diff(x)**2/8
    t=np.array(fyy[:-1])/8
    w=z+v[:,None,None]+t[:,None,None]*(h+h[:,None])+2.e-10
    assert np.isfinite(w).all() and 0<w.min() and w.max()<64
    return np.ascontiguousarray(w)

def modal_weights(y):
    # Integral of a cubic Hermite piece against 1 and the Fejer polynomial.
    # The columns correspond to left value, left derivative, right value,
    # right derivative. All arguments in the tables are exact dyadics.
    from flint import acb
    def moments(a,h):
        u=[arb(1)/(i+1) for i in range(4)]
        for m in range(1,32):
            k=2*arb.pi()*m
            coeff=arb(32-m)/16
            p=acb(0,k*a).exp()
            q=acb(0,k*(a+h)).exp()
            w=acb(0,k*h)
            v=(q-p)/w
            u[0]+=coeff*v.real
            for j in range(1,4):
                v=(q-j*v)/w
                u[j]+=coeff*v.real
        return u
    W=np.zeros((2,2,len(y)))
    for i,z in enumerate(np.diff(y)):
        h=as_ball(z)
        for j,U in enumerate(([arb(1)/u for u in range(1,5)],moments(as_ball(y[i]),h))):
            a,b,c,d=U
            W[j,0,i]+=centre(h*(a-3*c+2*d),2.e-16)
            W[j,0,i+1]+=centre(h*(3*c-2*d),2.e-16)
            W[j,1,i]+=centre(h*h*(b-2*c+d),5.e-20)
            W[j,1,i+1]+=centre(h*h*(d-c),5.e-20)
    return W

def functional(X,W):
    z=[]
    for a in W:
        val=math.fsum(float(x) for i in range(2) for j in range(2)
                      for x in (X[0,:,:,i*2+j*4]*np.outer(a[i],a[j])).ravel())
        z.append(val)
    return .5*z[0]+3.5*z[1]
