"""Linear thermal sources in covariance-normalized coordinates.

All states are even. Drift is -A. The diffusion convention is sqrt(2 D).
"""
import numpy as np
from scipy.linalg import expm, orth


def sym(A):
    return (A+A.T)/2


def skew(A):
    return (A-A.T)/2


def low(A):
    return np.linalg.eigvalsh(sym(A))[0]


def inner(A,B):
    return np.sum(A*B)


def entropy(A):
    J=skew(A)
    assert low(A)>0
    return inner(J,np.linalg.solve(sym(A),J))


def block(G,B):
    """Visible coordinates have unit decay rate, exact passive covariance e^-t I."""
    m=G.shape[1]
    return np.block([[np.eye(m), 2*G.T], [np.zeros_like(G), B]])


def transfer(G,B,s):
    return G.T@np.linalg.solve(B+s*np.eye(len(B)),G)


def cut(G,B,samples):
    X=np.hstack([np.linalg.solve(B+s*np.eye(len(B)),G) for s in samples])
    P=orth(X)
    return P.T@G,P.T@B@P


def experiment(A,H,s):
    R=H@np.linalg.solve(s*np.eye(len(A))+A,sym(A)@H.T)
    return (np.eye(len(H))-(1+s)*R)/2


def one(Z,s,H,grad=False):
    """Cost, in units of the visible decay, for a measured matrix of full rank."""
    L=Z.T@Z
    V=L+skew(Z)
    T=sym(Z)-L-s*H
    U,W=map(np.linalg.inv,(H,T))
    value=np.trace(U@L)+np.trace(W@L)+inner(U,V.T@W@V)
    if not grad:
        return value
    derivative=-U@(L+V.T@W@V)@U+s*W@(L+V@U@V.T)@W
    return value,sym(derivative)


def complete(Z,s,H):
    """X.T X=H, X.T G=Z.T, X.T B X=Z.T-sH."""
    X=np.linalg.cholesky(H).T
    U=np.linalg.inv(X)
    G=U.T@Z.T
    B=U.T@(Z.T-s*H)@U
    A=block(G,B)
    assert low(A)>0
    assert np.linalg.norm(transfer(G,B,s)-Z)<1e-9
    assert abs(entropy(A)-one(Z,s,H))<1e-9
    return G,B


def basis(n):
    for j in range(n):
        for i in range(j+1):
            V=np.zeros((n,n))
            V[i,j]=V[j,i]=1.
            yield V


def optimize(Z,s):
    M=sym(Z)-Z.T@Z
    assert s>0 and low(M)>0
    H=M/(2*s)
    E=list(basis(len(H)))
    hist=[]
    for j in range(70):
        value,g=one(Z,s,H,True)
        grad=np.array([inner(g,v) for v in E])
        hist.append([j,float(value),float(np.linalg.norm(grad)),float(low(H)),float(low(M-s*H))])
        if np.linalg.norm(grad)<1e-10:
            break
        U=np.linalg.inv(H)
        W=np.linalg.inv(M-s*H)
        L=Z.T@Z
        V=L+skew(Z)
        C=U@(L+V.T@W@V)@U
        D=W@(L+V@U@V.T)@W
        def hess(x):
            # dU=-UxU, dW=sWxW. The two mixed terms are transposes as operators.
            t=U@x@C+C@x@U+s*s*(W@x@D+D@x@W)
            t-=s*(U@V.T@W@x@W@V@U+W@V@U@x@U@V.T@W)
            return t
        A=np.array([[inner(hess(x),y) for y in E] for x in E])
        assert low(A)>0
        dy=np.linalg.solve(A,-grad)
        d=sum(u*v for u,v in zip(dy,E))
        if np.linalg.norm(d)<3e-16*max(np.linalg.norm(H),1.):
            break
        t=1.
        while True:
            trial=H+t*d
            if min(low(trial),low(M-s*trial))>0 and one(Z,s,trial)<=value+.1*t*inner(g,d)+1e-14*max(1,value):
                H=trial
                break
            t/=2
            assert t>1e-11
    return H,np.array(hist)


def normalized(A,P):
    L=np.linalg.cholesky(P)
    return np.linalg.solve(L,A@L)


def full_value(A,P,grad=False):
    M=A@P@A.T
    D=sym(A@P)
    U=np.linalg.inv(D)
    value=np.trace(U@M)-np.trace(A)
    if not grad:
        return value
    return value,sym(A.T@U@A-A.T@U@M@U)


def full_solver(A,columns):
    """Variable P fixes all columns selected by the observation constraints.

    The benchmark uses P=I as an interior initial realization. columns indexes
    the coordinate directions allowed to vary, i.e. the orthogonal complement.
    """
    n=len(A)
    E=[np.zeros((n,n)) for _ in basis(len(columns))]
    for a,z in zip(E,basis(len(columns))):
        a[np.ix_(columns,columns)]=z
    P=np.eye(n)
    hist=[]
    for j in range(65):
        val,G=full_value(A,P,True)
        grad=np.array([inner(G,e) for e in E])
        hist.append([j,float(val),float(np.linalg.norm(grad))])
        if np.linalg.norm(grad)<1e-11:
            break
        L=np.linalg.cholesky(P)
        M=np.linalg.solve(L,A@L)
        U=np.linalg.inv(M)
        D=sym(U)
        J=skew(U)
        W=np.linalg.inv(D)
        def second(x):
            Y=np.linalg.solve(L,np.linalg.solve(L,x).T)
            Y=sym(Y)
            D1=(J@Y-Y@J)/2
            D2=(D@Y@Y-2*Y@D@Y+Y@Y@D)/4
            return np.trace(2*W@D1@W@D1@W-W@D2@W)
        quad=[second(x) for x in E]
        K=np.array([[(second(x+y)-quad[i]-quad[k])/2 for k,y in enumerate(E)]
                    for i,x in enumerate(E)])
        assert low(K)>0
        d=sum(x*y for x,y in zip(E,np.linalg.solve(K,-grad)))
        Y=sym(np.linalg.solve(L,np.linalg.solve(L,d).T))
        t=1.
        while True:
            trial=sym(L@expm(t*Y)@L.T)
            if low(A@trial)>0 and full_value(A,trial)<=val+.12*t*inner(G,d)+1e-14*max(1,val):
                P=trial
                break
            t*=.5
            assert t>1e-10
    return P,hist


def scalar_lower(z,s):
    x=(z*np.sqrt(s)+np.sqrt(1+(s-1)*z))/(1-z)
    return x*x-1


def scalar_target(s,r):
    return r*(1+s)/(1+(1+s)**2)


def full_target(r):
    x=4/(r+np.sqrt(17*r*r-24*r+16))
    return 2*((1-2*r)*x*x+(4*r+2)*x+1)/((6-4*r)*x-x*x-1)


def middle(s1,s3):
    x,z=1+s1,1+s3
    return (x*z-1+np.sqrt((1+x*x)*(1+z*z)))/(x+z)-1


def threshold(s1,s2,s3):
    x,y,z=1+s1,1+s2,1+s3
    h=(y-x)*(z-y)/(x*z*(1+y*y))
    return h/(2+h)


def robust(s1,s2,s3,eps):
    """Positive lower bound from removing only the antisymmetric part of the hidden drift."""
    w=(s3-s2)/(s3-s1)
    a=w/scalar_target(s1,1.)/(1+eps)
    b=(1-w)/scalar_target(s3,1.)/(1+eps)
    c=1/scalar_target(s2,1.)/(1-eps)
    if a+b<=c:
        return 0.
    q=c*(s1+s3)-a*s1-b*s3
    # At a single point the equilibrium comparator loses a factor <=1+sigma/(8s).
    return 16*(a+b-c)*s1*s3/(q+np.sqrt(q*q+4*c*(a+b-c)*s1*s3))
