"""Structural tests. Numerical residuals here have a separate status from rigorous bounds."""
import csv, json
from math import atan,cos,exp,log,pi,sqrt,tanh,cosh,atanh,acosh,sinh
import numpy as np
from scipy import linalg as la
from scipy.optimize import brentq
from scipy.integrate import quad_vec

def write(name,rows):
    with open(name+'.csv','w',encoding='utf8',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)

def pencil(rng,cid):
    d=2+cid%5
    def ran():
        return (rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))/sqrt(2*d)
    t=ran()
    A=(t+t.conj().T)*.8
    I=np.eye(d)
    W=ran()
    B=I+W@W.conj().T
    # Stable invariant subspace in variables (f,f'-iAf).
    block=np.block([[1j*A,I],[B,1j*A]])
    T,U,c=la.schur(block,output='complex',sort='lhp')
    assert c==d
    D=-U[d:,:d]@la.inv(U[:d,:d])
    Z=1j*A-D
    R=la.solve_continuous_lyapunov(Z,-I)
    a=.99
    Q=I-2*a*R
    def N(y):
        F=la.inv((1j*y-a)*I-Z)
        return F@Q@F.conj().T
    y0=rng.normal()
    P=lambda y: la.inv((y*I-A)@(y*I-A)+B)
    P0=P(y0)
    integrated,quaderr=quad_vec(lambda y:N(y)*a/pi/((y-y0)**2+a*a),-np.inf,np.inf,
                             epsabs=1.e-11,epsrel=2.e-12)
    result=dict(case=cid,d=d,frequency=y0,commutator=la.norm(A@B-B@A),
        hermitian=la.norm(D-D.conj().T),riccati=la.norm(D@D+1j*(A@D-D@A)-B),
        min_D=la.eigvalsh(D).min(),max_R=la.eigvalsh(R).max(),min_Q=la.eigvalsh(Q).min(),
        factor=la.norm(P0-la.inv(1j*y0*I-Z)@la.inv(1j*y0*I-Z).conj().T),
        integration_estimate=quaderr,convolution=la.norm(P0-integrated))
    assert result['commutator']>1.e-5
    assert result['min_D']>=1-1.e-11 and result['max_R']<=.5+1.e-11
    assert result['min_Q']>=1-a-1.e-11
    assert max(result[k] for k in ('hermitian','riccati','factor','convolution'))<1.e-10
    return result

def local_forms(mu,edges,ys):
    # Arbitrary labelled channels, including self events. Entries are traffic and bias.
    num=len(mu)
    V=np.diag(mu)
    C=V.copy()
    K=np.broadcast_to(V,(len(ys),num,num)).astype(complex).copy()
    rate=np.zeros(num)
    balance=np.zeros(num)
    s=0.
    for i,j,W,p in edges:
        f=(1+p)/2
        g=(1-p)/2
        t=atanh(p)
        s+=2*W*p*t
        rate[i]+=W*f
        rate[j]+=W*g
        balance[i]+=W*p
        balance[j]-=W*p
        v=np.zeros(num)
        v[i]+=f
        v[j]-=g
        C+=2*W*np.outer(v,v)
        K[:,i,i]+=W*f
        K[:,j,j]+=W*g
        a=W*sqrt(f*g)*np.exp(1j*t*ys)
        K[:,i,j]-=a
        K[:,j,i]-=a.conj()
    assert np.max(abs(balance))<1e-10
    h=la.solve(C,mu)
    v=np.linalg.solve(K,np.broadcast_to(mu,(len(ys),num))[...,None])[...,0]
    assert np.max(abs(v))<=1.+1.e-10 and min(h)>=-1.e-10 and max(h)<=1.+1.e-10
    return dict(m=mu@h,s=s,rates=rate/mu,C=C,K=K,v=v,mu=mu,F=(v@mu).real)

def objective(model,word,wt):
    Q=np.einsum('ki,kij,kj->k',word.conj(),model['K'],word).real
    return wt@(2*(word@model['mu']).real-Q)

def cut(W,p,n):
    P=1-n**-8
    if p>P:
        W*=p/P
        p=P
    j=int(p*n**12)
    rho=p*n**12-j
    return [(W*amount,k/n**12) for k,amount in ((j,1-rho),(j+1,rho)) if amount>0]

def reduction(rng,cid):
    # Paired identical sites guarantee a nontrivial merge. Special high-bias cycles test clipping.
    n=2+cid%5
    q=n-1
    d=2+cid%3
    mu0=rng.dirichlet(np.ones(d)*5)
    mu=np.repeat(mu0/2,2)
    coeff=.2*q*min(mu)
    grid=[(1-1/(2*n**8)),rng.uniform(.2,.8)]
    edges=[]
    for p in grid:
        for i in range(2*d):
            edges.append((i,(i+2)%(2*d),coeff,p))
    for i in range(2*d):
        edges.append((i,i,q*mu[i]-2*coeff,0.))
    ys=np.arange(n*n)/n
    w=2/pi*np.diff(np.arctan(np.arange(n*n+1)/n))
    base=local_forms(mu,edges,ys)
    assert max(abs(base['rates']-q))<1.e-10
    def roundcoord(x):
        return np.trunc(x*n*n).astype(int)
    code=np.hstack((roundcoord(base['v'].real.T),roundcoord(base['v'].imag.T)))
    words,idx=np.unique(code,axis=0,return_inverse=True)
    size=len(words)
    idx=idx.flatten()
    assert size<2*d
    assigned=(words[:,:n*n]+1j*words[:,n*n:]).T/(n*n)
    amu=np.bincount(idx,weights=mu)
    lump=[(idx[i],idx[j],W,p) for i,j,W,p in edges]
    agg=local_forms(amu,lump,ys)
    out=[(i,j,a,u) for i,j,W,p in lump for a,u in cut(W,p,n)]
    final=local_forms(amu,out,ys)
    # Two-sheet replacement and its inverse calculation.
    pairs=[]
    for i,j,W,p in out:
        if i==j:
            pairs.extend(((i,i+size,W/2,p),(i+size,i,W/2,p)))
        else:
            pairs.extend(((i,j,W/2,p),(i+size,j+size,W/2,p)))
    sheet=local_forms(np.tile(amu,2)/2,pairs,ys)
    change=max(abs(sheet['m']-final['m']),abs(sheet['s']-final['s']),
               max(abs(sheet['F']-final['F'])))
    row=dict(case=cid,n=n,sites=2*d,cells=size,rate=max(final['rates']),
       word_loss=w@base['F']-objective(agg,assigned,w),
       clock_merge=agg['m']-base['m'],clock_clip=final['m']-agg['m'],
       entropy_loss=final['s']-base['s'],
       movie_loss=objective(agg,assigned,w)-objective(final,assigned,w),
       sheet_error=change)
    tol=1.e-10
    assert row['word_loss']<=2*(1+2*q)/n**4+tol
    assert row['clock_merge']<=tol and row['clock_clip']<=2*q/n**8+tol
    assert row['entropy_loss']<=4*q/n**4+tol
    assert row['movie_loss']<=(7*q+2*q*(1+n))/n**4+tol
    assert change<tol and row['rate']<=2*q+tol
    return row

def block(rng,cid):
    n=2+cid%5
    d=3+cid%4
    q=n-1
    ys=np.linspace(-3.,3.,7)
    mu=rng.dirichlet(np.ones(d))
    J=rng.uniform(.01,.6)
    ps=rng.uniform(.15,.95,d)
    edges=[(i,(i+1)%d,J/ps[i],ps[i]) for i in range(d)]
    obj=local_forms(mu,edges,ys)
    I=np.eye(d)
    # Solve two successive resolvents. The old mass matrix is included in K.
    Ky=(obj['K']-np.diag(mu))/mu[None,:,None]
    tilt=n*np.linalg.inv(n*I+Ky)
    stopped=np.linalg.inv(n*I-q*tilt)
    observed=np.einsum('i,kij->k',mu,stopped)
    err=max(abs(observed-(1+q*obj['F'])/n))
    # First two signed-count moments obtained without using precision formulas.
    L=[np.zeros((d,d)) for k in range(3)]
    for i,j,W,p in edges:
        for a,b,sign in ((i,j,1),(j,i,-1)):
            rate=W*(1+sign*p)/(2*mu[a])
            for k in (0,1,2):
                L[k][a,b]+=rate*sign**k
            L[0][a,a]-=rate
    def deriv(A,B,C):
        G=la.inv(A)
        H=G@B@G
        return G,H,G@C@G+2*H@B@G
    Z,V,U=deriv(I-L[0],L[1],L[2])
    H0,H1,H2=deriv(n*I-L[0],L[1],L[2])
    G,F1,F2=deriv(n*I-q*n*H0,q*n*H1,q*n*H2)
    e1=abs(mu@(F1-q/n*V)@np.ones(d))
    e2=abs(mu@(F2-q/n*U)@np.ones(d))
    assert max(err,e1,e2)<1.e-9
    return dict(case=cid,n=n,states=d,tilted_error=err,mean_error=e1,second_error=e2)

def calibration(H,bridge):
    # Three one-site components before loop removal. m=1/2, s=2.
    # Use an interior base x0=1.5, t0=.75 and high component xH=1.
    m=.5
    s=2.
    x0=1.5
    t0=.75
    p0=tanh(t0)
    s0=2*t0/(x0*p0)
    m0=x0/(2+x0)
    pH=tanh(brentq(lambda t:2*t/tanh(t)-H,1.e-10,H))
    trueH=2*atanh(pH)/pH
    w0=((1-m)-(1-1/3)*s/trueH)/((1-m0)-(1-1/3)*s0/trueH)
    def make(w):
        v=(s-w*s0)/trueH
        mu=np.array([w,1-w-v,v])
        assert min(mu)>0
        edges=[(0,0,w/x0/p0**2,p0),(2,2,v/pH**2,pH),(0,1,bridge,0.),(1,2,bridge,0.)]
        return local_forms(mu,edges,np.array([0.,1.]))
    w=brentq(lambda y:make(y)['m']-m,w0-.06,w0+.06,xtol=1.e-14)
    result=make(w)
    assert abs(result['m']-m)<2e-12 and abs(result['s']-s)<2.e-12
    return dict(heat=H,bridge=bridge,w_zero=w0,w=w,idle=result['mu'][1],
            high=result['mu'][2],m=result['m'],s=result['s'])

def run():
    rng=np.random.default_rng(151221)
    trials={}
    for name,func,count in [('factor',pencil,32),('compression',reduction,60),('blocks',block,48)]:
        rows=[func(rng,i) for i in range(count)]
        write(name,rows)
        trials[name]=rows
    rows=[calibration(H,b) for H in (6,10,15,20) for b in (1e-4,1e-6,1e-8)]
    write('calibration',rows)
    for name,key in [('factor','convolution'),('compression','sheet_error'),('blocks','second_error')]:
        print(name,key,max(row[key] for row in trials[name]))
    print('exact calibration numerical residuals',max(abs(a['m']-.5) for a in rows),max(abs(a['s']-2) for a in rows))
if __name__=='__main__':
    run()
