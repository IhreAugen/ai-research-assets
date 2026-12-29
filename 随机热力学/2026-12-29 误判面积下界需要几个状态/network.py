"""Direct finite matrices and diagnostics. Keep distinct channels separate."""
from math import pi, sqrt, sin, cos, atanh, tanh, log, exp
import numpy as np
from scipy.linalg import solve
from scipy.integrate import quad
from scipy.optimize import brentq

def topology(mass,edges):
    """Stationary flows, explicit channels, and both directed rates."""
    n=len(mass)
    m=np.array(mass,float)
    assert abs(m.sum()-1)<2e-12 and min(m)>0
    Q=np.zeros((n,n))
    F=np.zeros((n,len(edges)))
    R=np.empty(len(edges))
    j=np.empty(len(edges))
    b=np.zeros((n,len(edges)))
    for e,(i,h,f,g) in enumerate(edges):
        assert f>0 and g>0 and i!=h
        F[i,e]=f
        F[h,e]=-g
        b[i,e]=-1
        b[h,e]=1
        Q[i,h]+=f/m[i]
        Q[h,i]+=g/m[h]
        R[e]=f+g
        j[e]=f-g
    assert np.linalg.norm(b@j,np.inf)<2e-11*max(1.,abs(j).max())
    Q-=np.diag(Q.sum(axis=1))
    assert np.linalg.norm(m@Q,np.inf)<1e-12*max(1.,np.max(abs(Q)))
    assert np.linalg.matrix_rank(b)==n-1
    return m,Q,F,R,j,b

def gram(mass,edges,lam=0.):
    m,Q,F,R,j,b=topology(mass,edges)
    Z=np.diag(m)-np.outer(m,m)
    C=(F/R)@F.T
    h=solve(C+lam/2*Z,m,assume_a='pos')
    d=j/R*(abs(b).T@h)/2
    assert abs(j@d-1)<3e-9
    sig=sum((f-g)*(log(f)-log(g)) for i,k,f,g in edges)
    return sig,m@h,d

def covariant(mass,edges,lam=0.):
    """Minimize the full current covariance, not the vertex Gram matrix.

    For a unit jump observable, solve the Poisson equation on states,
    form the covariance on channels, then minimize on the cycle quotient
    at zero or on all channels for positive cutoff.
    """
    m,Q,F,R,j,b=topology(mass,edges)
    n=len(m)
    shift=np.ones((n,1))@m[None,:]
    chi=solve(lam*np.eye(n)-Q+shift,F/m[:,None]-j[None,:])
    A=np.eye(len(j))+b.T@chi
    K=A.T@(R[:,None]*A)+2*lam*chi.T@(m[:,None]*chi)
    if lam==0:
        from scipy.linalg import null_space
        V=null_space(b)
        assert np.max(abs(K@b.T))<2e-9*max(1,np.max(abs(K)))
    else:
        V=np.eye(len(j))
    mat=V.T@K@V
    d=V@solve(mat,V.T@j,assume_a='pos')
    d/=j@d
    return d@K@d,K,d

def kernel(mass,edges,lam=0.):
    m=np.asarray(mass,float)
    n=len(m)
    i,k,f,g=[np.array(z) for z in zip(*edges)]
    w=np.sqrt(f*g)
    t=.5*(np.log(f)-np.log(g))
    diag=lam*m+np.bincount(i,f,minlength=n)+np.bincount(k,g,minlength=n)
    def evaluator(y,phase=False):
        # Batch of Hermitian matrices, repeated ordered pairs must ADD.
        y=np.atleast_1d(y)
        v=np.sign(t) if phase else t
        cross=-np.exp(1j*y[:,None]*v[None,:])*w
        mat=np.zeros((len(y),n,n),complex)
        ids=np.arange(n)
        mat[:,ids,ids]=diag
        for j,(a,b) in enumerate(zip(i,k)):
            mat[:,a,b]+=cross[:,j]
            mat[:,b,a]+=cross[:,j].conj()
        ans=m@np.linalg.solve(mat,np.broadcast_to(m[:,None],(len(y),n,1)))
        assert abs(ans.imag).max()<2e-9 and min(ans.real[:,0])>0
        return ans.real[:,0]
    return evaluator

def folded(mass,edges,e,lam=0.,N=512):
    """Full inverse, equal magnitude half-affinities on every carrying edge."""
    theta=(np.arange(N)+.5)*pi/N
    fac=e/(1-sqrt(1-e*e)*np.cos(theta))
    fun=kernel(mass,edges,lam)
    t=[abs(.5*(log(a)-log(b))) for i,j,a,b in edges if a!=b]
    assert max(abs(u-atanh(e)) for u in t)<1e-11
    return (lam or 1.)*np.mean(fac*fun(theta,phase=True))

def ring(start,r,d,e):
    return [(start+i,start+(i+1)%r,d*(1+e)/(2*r*e*e),d*(1-e)/(2*r*e*e)) for i in range(r)]

def build(r,e,p,d1,d2,J):
    return ([p/r]*r+[(1-p)/r]*r,ring(0,r,d1,e)+ring(r,r,d2,e)+[(0,r,J,J)])

def ideal_rates(mass,edges):
    return [(i,j,f/mass[i],g/mass[j]) for i,j,f,g in edges]

def recover(n,rates):
    Q=np.zeros((n,n))
    for i,j,a,b in rates:
        Q[i,j]+=a
        Q[j,i]+=b
    Q-=np.diag(Q.sum(axis=1))
    K=Q.T.copy()
    K[-1]=1
    m=solve(K,np.eye(n)[-1])
    return m,[(i,j,m[i]*a,m[j]*b) for i,j,a,b in rates]

def positive_ring(m,k,e,J,r,lam):
    """Solve the two-contact problem and retune after attaching one bridge."""
    assert 0<m<(1+sqrt(3))/3 and m*k>1
    ke=1+(k-1)*e/atanh(e)
    assert m*ke>1
    t2=lambda l:(m-l)/(1-ke*l)
    def H(l):
        u=min(1.,t2(l))
        p=sqrt((1-l)/(1+3*l))
        q=sqrt((1-u)/(1+3*u))
        return p*q*(3*(p*p+3*p*q+q*q)+2)-1
    l=brentq(H,0,min(.5,(1-m)/(ke-1)),xtol=1e-15)
    u=t2(l)
    p=(u-m)/(u-l)
    d1=p*lam*(1-l)/(2*l)
    d2=(1-p)*lam*(1-u)/(2*u)
    target=2*m/(1-m)/lam
    def cost(y):
        net=build(r,e,p,d1+y,d2-y,J)
        return gram(*net,lam)[1]-target
    hi=.4*d2
    assert cost(0)<0 and cost(hi)>0
    shift=brentq(cost,0,hi,xtol=8e-16)
    mass,edges=build(r,e,p,d1+shift,d2-shift,J)
    return mass,edges,p,d1+shift,d2-shift,shift,l,u

def rare(s,sigma,cost,lam,e,R):
    """One extra high-affinity edge, a directed return run and a base ring."""
    j=s//2
    A=atanh(e)/e
    def network(D):
        base=ring(0,s,D,e)
        _,_,a,b=base[0]
        j0=a-b
        def sigloss(I):
            return 2*D*A+2*R*I+j*((j0+I)*log((a+I)/b)-j0*log(a/b))-sigma
        I=brentq(sigloss,0,sigma/(2*R),xtol=1e-17)
        rr=exp(-2*R)
        net=([(i,k,f+I if i<j else f,g) for i,k,f,g in base]+
             [(j,0,I/(1-rr),I*rr/(1-rr))])
        return net,I
    m=[1/s]*s
    def price(D):
        return gram(m,network(D)[0],lam)[1]-cost
    lo=.2/cost
    hi=min(1.4/cost,.49*sigma/A)
    assert price(lo)>0 and price(hi)<0
    D=brentq(price,lo,hi,xtol=1e-15)
    edges,I=network(D)
    return m,edges,D,I
