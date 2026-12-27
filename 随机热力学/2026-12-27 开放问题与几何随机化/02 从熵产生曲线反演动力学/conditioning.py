"""High precision conditioning of the scalar-response inverse (CPU)."""
import os
for _key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[_key]='3'
import random
import csv
from pathlib import Path
import mpmath as mp
import numpy as np
from scipy.linalg import expm, null_space
HERE=Path(__file__).resolve().parent

def matrix(n,seed=105):
    rng=random.Random(seed+31*n)
    w=[[rng.randrange(8,17) for _ in range(n)] for j in range(n)]
    return mp.matrix([[mp.mpf(v)/sum(row) for v in row] for row in w])

def state(P):
    n=P.rows
    one=mp.ones(n,1)
    pi=mp.lu_solve(mp.eye(n)-P.T+one*one.T,one)
    Z=(mp.eye(n)-P+one*pi.T)**(-1)
    return pi,Z

def scalar(P,z):
    pi,Z=state(P)
    X=mp.diag(pi)*((1-z)*P+z*(P*P))
    return mp.fsum(X[i,j]*mp.log(X[i,j]/X[j,i]) for i in range(P.rows) for j in range(P.rows))

def gradient(P,z,pi,Z,square):
    n=P.rows
    W=(1-z)*P+z*square
    F=mp.diag(pi)*W
    H=mp.zeros(n)
    for i in range(n):
        for j in range(n):
            x=F[i,j]/F[j,i]
            H[i,j]=mp.log(x)+1-1/x
    v=mp.matrix([sum(W[i,j]*H[i,j] for j in range(n)) for i in range(n)])
    A=mp.diag(pi)*H
    U=(1-z)*A+z*(P.T*A+A*P.T)+pi*(Z*v).T
    return [U[i,j]-U[i,i] for i in range(n) for j in range(n) if i!=j]

def validation():
    with mp.workdps(85):
        P=matrix(4)
        h=mp.mpf('1.e-25')
        z=mp.mpf('.37')
        G=gradient(P,z,*state(P),P*P)
        for c,(i,j) in enumerate((i,j) for i in range(4) for j in range(4) if i!=j):
            U=mp.zeros(4)
            U[i,j]=h
            U[i,i]=-h
            diff=(scalar(P+U,z)-scalar(P-U,z))/(2*h)
            assert abs(diff-G[c])<mp.mpf('1.e-40')

def log_amplification(n,prec):
    """The Frobenius norm of the inverse is an absolute RMS noise amplification."""
    with mp.workdps(prec):
        P=matrix(n)
        pi,Z=state(P)
        square=P*P
        m=n*(n-1)
        nodes=[mp.sin((2*k+1)*mp.pi/(4*m))**2 for k in range(m)]
        J=mp.matrix([gradient(P,z,pi,Z,square) for z in nodes])
        A=J**(-1)
        err=mp.norm(J*A-mp.eye(m))
        assert err<mp.mpf('1.e-24'),err
        return [float(mp.log10(mp.norm(A))),float(mp.log10(mp.norm(J)*mp.norm(A))),
                mp.nstr(err,5),float(scalar(P,0))]

def continuous():
    """Noiseless commutation step, with analytic alias control."""
    rng=np.random.default_rng(54)
    for n in range(3,11):
        Q=rng.uniform(.04,.4,(n,n))
        Q-=np.diag(Q.sum(1))
        pi=np.linalg.solve(Q.T+np.ones((n,n)),np.ones(n))
        C,E=[np.diag(pi)@(expm(t*Q)-np.eye(n)) for t in (1.,2**.5)]
        cols=np.array([(np.outer(C[:,i],E[i])-np.outer(E[:,i],C[i])).ravel() for i in range(n)]).T
        V=null_space(cols,rcond=1.e-10)
        assert V.shape==(n,1)
        rec=(1./V[:,0])
        rec/=rec.sum()
        err=max(abs(pi-rec))
        assert err<1.e-9
        print('commutation',n,'stationary_max_error','%.3g'%err)
    n=4
    u=np.array([1.,-1.,0.,0.])/np.sqrt(2.)
    v=np.array([0.,0.,1.,-1.])/np.sqrt(2.)
    A=np.outer(u,v)-np.outer(v,u)
    Q=14.*(np.ones((n,n))/n-np.eye(n))
    W=Q+2*np.pi*A
    for t in [1.,2.]:
        assert np.max(abs(expm(Q*t)-expm(W*t)))<3.e-14
    assert np.max(abs(expm(Q*np.sqrt(2))-expm(W*np.sqrt(2))))>1.e-10
    mask=~np.eye(n,dtype=bool)
    print('integer alias EPR',np.sum(W[mask]*np.log(W[mask]/W.T[mask]))/n)

if __name__=='__main__':
    validation()
    continuous()
    with (HERE/'conditioning.csv').open('w',encoding='utf-8',newline='') as fh:
        w=csv.writer(fh)
        w.writerow('n dimension digits log10_Finv log10_Fcond residual sigma0'.split())
        for n in range(3,10):
            prec=70+3*n*(n-1)
            a=log_amplification(n,prec)
            b=log_amplification(n,prec+35)
            assert abs(a[0]-b[0])<1.e-7
            print(n,prec,b,flush=True)
            w.writerow([n,n*(n-1),prec+35,*b])
            fh.flush()
