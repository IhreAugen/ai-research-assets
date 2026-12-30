"""Any-dimensional stress tests of the contact, Jensen and projection steps."""
import math
import numpy as np
from model import table, interpolate, threshold, f, float_solution
from scipy.optimize import brentq
from scipy.linalg import block_diag

def stats(S,J,g,x):
    B=S+J
    z=np.array([g@np.linalg.solve(B+s*np.eye(len(S)),g) for s in x])
    energy=np.trace(J.T@np.linalg.solve(S,J))
    return z,energy

def contact(S,J,g,x):
    z,E=stats(S,J,g,x)
    n=len(S)
    I=np.eye(n)
    Q=lambda s:S+s*I-J@np.linalg.solve(S+s*I,J)
    v=np.linalg.solve(Q(x[1]),g)
    v=v/np.linalg.norm(v)
    rho=(v@g)**2
    b=v@S@v
    c,U=np.linalg.eigh(S)
    m=(U.T@J@v)**2
    cap=np.array([(s+b+sum(m/(s+c)))/rho for s in x])
    assert abs(cap[1]*z[1]-1)<1e-10 and min(cap*z)>1-1e-10
    total=sum(m*(1/b+1/c))
    assert E+1e-10>=total
    a,w,d=x
    L=m/((a+c)*(w+c)*(d+c))
    mu=sum(L*c)/sum(L)
    var=sum(L*(c-mu)**2)/sum(L)
    one=sum(L)*(mu+a)*(mu+w)*(mu+d)
    bc=b+var*sum(L)
    assert max(abs(cap-np.array([(s+bc+one/(s+mu))/rho for s in x])))<1e-9
    jensen=one*(1/bc+1/mu)
    assert total+1e-10>=jensen
    X=np.stack([np.linalg.solve(S+J+s*I,g) for s in x],axis=1)
    P=np.linalg.qr(X)[0]
    z1,E1=stats(P.T@S@P,P.T@J@P,P.T@g,x)
    assert E1<E+1e-9 and max(abs(1-z1/z))<1e-9
    return dict(dimension=n,hidden=E,compressed=E1,contact=total,one_pole=jensen,
                cap_a=z[0]*cap[0]-1,cap_w=z[1]*cap[1]-1,cap_d=z[2]*cap[2]-1,
                variance=var,residual=max(abs(z-z1)))

def run():
    rng=np.random.default_rng(70991)
    checks=[]
    for n in (2,3,4,6,9,15,28,49):
        for k in range(54):
            g=rng.normal(size=n)
            Q=np.linalg.qr(rng.normal(size=(n,n)))[0]
            S=Q@np.diag(np.exp(rng.uniform(-3,3,n)))@Q.T
            M=rng.normal(size=(n,n))/math.sqrt(n)
            J=(M-M.T)*math.exp(rng.uniform(-2,1))
            x=(.5,1,2) if k%2==0 else (.04,3.2,33.)
            checks.append(dict(test=k,**contact(S,J,g,x)))
    table('contact',checks)
    # Quantify escape of a slow, finite and fast third coordinate
    C,E,F,b,m,rho=float_solution((.5,1,2),0)
    J0=np.array([[0,math.sqrt(m)],[-math.sqrt(m),0]])
    g=np.array([math.sqrt(rho),0])
    tests=[]
    for log in (-8,-4,-1,0,2,4,8):
        for mode in ['extra','slow_link','silent','finite_slice']:
            D=10.**log
            for j in range(6):
                h=10.**(-1-j/2)
                S=np.diag([b,C,D])
                J=block_diag(J0,0.)
                G=np.r_[g,0.]
                if mode=='extra':
                    G[-1]=h*math.sqrt(1+D)
                if mode=='slow_link':
                    J[0,2]=h*math.sqrt(D/(1+D))
                    J[2,0]=-J[0,2]
                if mode=='finite_slice':
                    S[2,1]=S[1,2]=h*math.sqrt(C*D)
                z,e=stats(S,J,G,(.5,1,2))
                # Local optimum of the perturbed triple via the derivative.
                from model import slope,weak
                x=(.5,1,2)
                p=interpolate(x,1/z)
                c=brentq(lambda y:slope(x,p,y),.05,.9)
                w=weak(x,p,c)[0]
                tests.append(dict(mode=mode,rate=D,h=h,true_cost=e,perturbed_limit=w,
                                  slack=e-w,ratio=(e-w)/h**2))
                assert e>=w-1e-12
    table('extra',tests)
    curves=[]
    for name,x in [('original',(.5,1.,2.)),('lossless',(3.,6.,12.)),
                   ('broad',(.5,3.5,100.))]:
        for i in range(501):
            e=i/20000
            c,E,F,b,m,rho=float_solution(x,e)
            old=0.
            if e<threshold(*x):
                a,w,d=x
                t=(d-w)/(d-a)
                def cmp(K):
                    return (t*f(a)/(1+K/(8*a))+(1-t)*f(d)/(1+K/(8*d)))/(1+e)-f(w)/(1-e)
                old=brentq(cmp,0,100)
                assert old<=E+1e-10
            curves.append(dict(design=name,epsilon=e,c=c,limit=E,old_bound=old,
                               right_slope=F,b=b,m=m,rho=rho,active=int(E>0)))
    table('curves',curves)
    print('Compression, third-coordinate and tolerance rows:',len(checks),len(tests),len(curves))

if __name__=='__main__':
    run()
