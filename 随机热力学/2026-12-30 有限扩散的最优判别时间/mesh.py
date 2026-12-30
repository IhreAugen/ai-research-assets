"""Dimensionless coordinates including both endpoints of a symmetry wedge."""
import numpy as np
from scipy.linalg import solve_banded
def grid(n,k,xstretch=.085,ystretch=.040):
    c=ystretch if k else xstretch
    L=.5 if k else .875
    z=c*np.sinh(np.arcsinh(L/c)*np.linspace(0,1,n+1))
    return np.ldexp(np.rint(np.ldexp(z,33)),-33)
def field(y):
    a=32*np.square(np.sinc(32*y)/np.sinc(y))
    return .125+.875*np.outer(a,a)
def oneSide(s):
    h=np.diff(s)
    q=2/(h[:-1]+h[1:])
    return np.array([np.r_[0.,q/h[:-1],2/h[-1]**2],np.r_[2/h[0]**2,q/h[1:],0.]])
def data(n,lam):
    x=grid(n,0);y=grid(n,1)
    A=oneSide(x);B=oneSide(y)
    O=lam*.5*np.exp(-4*x)
    r=field(y)
    return x,y,A,B,O,r,2*np.cosh(4*x)

def deriv(A,x,axis):
    z=np.moveaxis(A,axis,0)
    n=len(x)-1
    # Clamped cubic spline slopes via a tridiagonal solve.
    h=np.diff(x)
    B=np.zeros((3,n-1))
    B[0,1:]=1/h[1:-1]
    B[2,:-1]=1/h[1:-1]
    B[1]=2/h[1:]+2/h[:-1]
    d=np.diff(z,axis=0)/h[:,None,None]**2
    b=(3*(d[:-1]+d[1:])).reshape(n-1,-1)
    dst=np.zeros_like(z)
    dst[1:-1]=solve_banded((1,1),B,b,overwrite_b=True).reshape(z[1:-1].shape)
    return np.moveaxis(dst,0,axis)

def pieces(Q,x,y):
    X=np.empty((*Q.shape,8))
    X[:,:,:,0]=Q
    for k,z in enumerate([x,y,y]):
        for j in range(2**k):
            X[:,:,:,2**k+j]=deriv(X[:,:,:,j],z,k)
    return X

def change(A,k,z,scale):
    a=np.moveaxis(A,k,0)
    v=np.empty_like(a)
    p=np.diff(z)
    b=p[1:]/(p[:-1]+p[1:])
    v[1:-1]=b[:,None,None]*a[:-2]+(1-b[:,None,None])*a[2:]
    v[0]=a[1]
    v[-1]=a[-2]
    if not k:v[-1]=a[-1]
    return np.moveaxis(a+(v-a)*(scale/3),0,k)
