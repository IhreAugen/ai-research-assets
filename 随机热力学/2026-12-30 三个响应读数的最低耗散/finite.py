"""Finite-amplitude checks. A trial curve is an upper bound, at any r."""
import math
import numpy as np
import mpmath as mp
from model import table, report, f, hidden, interpolate, float_solution, two, target, threshold
mp.mp.dps=67

def full(r):
    x=4/(r+mp.sqrt(17*r*r-24*r+16))
    return 2*((1-2*r)*x*x+(4*r+2)*x+1)/((6-4*r)*x-x*x-1)

def fixed(x,c,r):
    p=interpolate(x,tuple(map(f,x)))
    b,m,rho=hidden(x,p,c)
    return two(b,m,rho,c,r,sqrt=mp.sqrt)[0]

def adjust(r):
    def Z(t):
        return mp.diff(lambda c:fixed((3*t,6*t,12*t),c,r),1)
    t=mp.findroot(Z,(1,1+mp.mpf('.81')*r))
    assert abs(Z(t))<mp.mpf('1e-48')
    return t

def primitive(b,m,rho,c,r,u,j):
    # Original 3-dimensional OU process and conjugate input.
    g=math.sqrt(rho*r)
    drift=np.array([[1,2*g,0],[0,b,(1+u)*j],[0,(u-1)*j,c]])
    D=(drift+drift.T)/2
    J=(drift-drift.T)/2
    cost=float(np.trace(J.T@np.linalg.solve(D,J)))
    return drift,D,cost

def check_trial(x,r,c,eps=0):
    pars=interpolate(x,target(x,eps))
    b,m,rho=hidden(x,pars,c)
    cost,u,j,t=two(b,m,rho,c,r,sqrt=mp.sqrt)
    A,D,val=primitive(*map(float,(b,m,rho,c,r,u,j)))
    lo=float(np.linalg.eigvalsh(D)[0])
    assert lo>0
    f0=np.array([1.,0.,0.])
    assert np.array_equal(A@f0,f0)
    err=abs(val-float(cost))
    assert err<2e-11*max(val,1)
    residual=[]
    for s,goal in zip(map(float,x),target(x,eps)):
        q=np.linalg.solve(A+s*np.eye(3),D@f0)[0]
        measured=(1-(1+s)*q)/2
        residual.append(abs(measured-float(r/goal)))
    assert max(residual)<5e-15
    return dict(trial=float(cost),b=float(b),m=float(m),rho=float(rho),
                c=float(c),u=float(u),j=float(j),t=float(t),lambda_min=lo,
                response_error=max(residual),cost_error=err)

def select(x,r,guess):
    root=mp.findroot(lambda c:mp.diff(lambda u:fixed(x,u,r),c),
                     (guess,guess*mp.mpf('1.001')))
    assert mp.diff(lambda u:fixed(x,u,r),root,2)>0
    return root

def run():
    rows=[]
    last=None
    for i in sorted(set(range(1,121)) | {2**(-k) for k in range(1,11)}):
        r=mp.mpf(i)/1000
        orig=tuple(map(mp.mpf,(.5,1,2)))
        base=tuple(map(mp.mpf,(3,6,12)))
        tuned=adjust(r)
        X=tuple(tuned*s for s in base)
        c=select(base,r,1-r/2)
        p=select(orig,r,mp.mpf('.348')-r/10)
        loss=full(r)-fixed(base,c,r)
        assert 0<loss and abs(full(r)-fixed(X,1,r))<mp.mpf('1e-48')
        for name,x,h in [('original',orig,p),('lossless',base,c),('adjusted',X,mp.mpf(1))]:
            row=check_trial(x,r,h)
            rows.append(dict(design=name,r=float(r),a=float(x[0]),w=float(x[1]),
                             d=float(x[2]),full=float(full(r)),**row))
        if last is None:
            assert abs((tuned-1)/r-mp.mpf(239)/312)<2e-6
            assert abs(loss/r**2-mp.mpf(57121)/370976)<2e-6
        last=r
    table('amplitudes',rows)
    stress=[]
    for i in [125,250,375,500,625,750,875,950,990,999]:
        r=mp.mpf(i)/1000
        x=tuple(map(mp.mpf,(.5,1,2)))
        c=select(x,r,mp.mpf('.35')-r*r*mp.mpf('.23'))
        trial=check_trial(x,r,c)
        assert 1.14<trial['trial']<full(r)
        stress.append(dict(r=float(r),full=float(full(r)),**trial))
    table('stress',stress)
    angles=[]
    for k in [1,25,50,75,90,99]:
        r=k/100
        x=(.5,1.,2.)
        c=float_solution(x,0)[0]
        b,m,rho=hidden(x,interpolate(x,target(x,0)),c)
        U,u,j,t=two(b,m,rho,c,r)
        lim=math.sqrt((b-r*rho)/(b-r*rho+m/c))
        assert lim>u
        for v in np.linspace(-.98,.98,99):
            w=lim*v
            _,D,s=primitive(b,m,rho,c,r,w,math.sqrt(m/(1-w*w)))
            assert np.linalg.eigvalsh(D)[0]>0 and s>U-1e-12
            angles.append(dict(r=r,c=c,relative=v,u=w,cost=s,optimum=U,chosen=u))
    table('tilt',angles)
    report('physical',dict(trials=len(rows)+len(stress),tilts=len(angles),
           max_response_error=max(r['response_error'] for r in rows+stress),
           max_cost_error=max(r['cost_error'] for r in rows+stress),
           min_mobility=min(r['lambda_min'] for r in rows+stress)))
    print('Direct matrix checks:',len(rows)+len(stress),'trials and',len(angles),'tilts')

if __name__=='__main__':
    run()
