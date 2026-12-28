"""Independent endpoint, heat and pulse checks, plus deterministic figure data.
Python 3.12, NumPy, SciPy, mpmath. Run from the paper directory with asserts enabled.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[var]='1'
from pathlib import Path
from fractions import Fraction as F
import csv
import json
import platform
from math import log, sqrt
import mpmath as mp
import numpy as np
import scipy
from scipy.special import roots_jacobi, roots_legendre, logit, xlogy, ellipk, ellipj
from scipy.integrate import solve_ivp
from optimize import generate

a,b,c=.1,.3,.5


def save(name,rows):
    with open(name+'.csv','w',encoding='utf-8',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def entropy(p):
    return -xlogy(p,p)-xlogy(1-p,1-p)


def exact_examples():
    A,B,C=F(1,10),F(3,10),F(1,2)
    for x,y,eps in [(F(1,4),F(3,4),F(0)),(F(29,72),F(61,72),F(1,45))]:
        f=[C-B-(C-A)*(y**r-x**r) for r in [1,2]]
        assert f==[eps,-eps]
        # Residual certificate for signed weights (2y,-1).
        assert (C-B)*(2*y-1)-(C-A)*(y-x)**2==eps*(2*y+1)
        if eps:
            assert x*x*2*(1-x)/(1+x)>y*(1-y)
        else:
            assert sum((C-A)*(1-(x/y)**r)/2 for r in (1,2))==F(14,45)
    return dict(whole_band=['29/72','61/72','1/45'],two_rates=['1/4','3/4','0'],
                exact_heat='(14/45)*log(9)',two_rate_minimum='log(4)',
                band_minimum='log(72/29)')


def phi(z,n,m):
    """Shifted Jacobi polynomials with half the weight attached."""
    b=2*m-2
    x=2*z-1
    P=np.empty((n,len(x)))
    P[0]=z**(m-1)
    if n>1:
        P[1]=((b+2)*x-b)*0.5*P[0]
    for l in range(2,n):
        t=2*l+b
        P[l]=((t-1)*(t*(t-2)*x-b*b)*P[l-1]-2*(l-1)*(l-1+b)*t*P[l-2])/(2*l*(l+b)*(t-2))
    P*=np.sqrt(2*np.arange(n)+b+1)[:,None]
    return P


def roots(n,m,verbose=False):
    # Gauss-Jacobi zeros initialize the nonlinear sign-moment equations.
    z=(roots_jacobi(n,.5,2*m-1.5)[0]+1)/2
    u,w=roots_legendre((n+m)//2)
    def moments(z):
        left=np.r_[0,z]
        right=np.r_[z,1]
        xx=left[:,None]+(right-left)[:,None]*((1+u)*.5)
        ww=((right-left)*((-1.)**np.arange(n+1)))[:,None]*(.5*w)
        # Blocking limits transient memory without changing the equations.
        g=np.zeros(n)
        for start in range(0,n+1,32):
            sl=slice(start,start+32)
            g+=phi(xx[sl].ravel(),n,m)@ww[sl].ravel()
        return g
    for k in range(30):
        f=moments(z)
        J=phi(z,n,m)*(2*(-1.)**np.arange(n))
        dz=np.linalg.solve(J,f)
        if verbose: print(k,z[0],np.linalg.norm(f,np.inf),np.linalg.norm(dz,np.inf),np.linalg.cond(J))
        if np.max(abs(dz))<2.e-15: break
        div=1
        while np.min(np.diff(np.r_[0,z-dz/div,1]))<=0 and div<1.e6:
            div*=2
        z-=dz/div
    assert np.max(abs(f))<1e-11 and np.min(np.diff(np.r_[0,z,1]))>0
    return z,k,max(abs(f)),np.linalg.cond(J)


def step_solution(times,r):
    """Independent propagation in physical time. Heat and entropy use different formulas."""
    p=np.full(r.shape,c)
    Q=np.zeros_like(p)
    S=np.zeros_like(p)
    trace=[dict(t=0.,u=a,p1=c,p2=c)]
    for j,(t0,t1) in enumerate(zip(times,times[1:])):
        u=c if j%2 else a
        p1=p+(u-p)*(-np.expm1(-r*(t1-t0)))
        Q+=logit(u)*(p1-p)
        S+=entropy(p1)-entropy(p)+logit(u)*(p1-p)
        if len(r)==8:
            for t in np.linspace(t0,t1,101):
                v=u+(p-u)*np.exp(-r*(t-t0))
                trace.append(dict(t=t,u=u,p1=v[0],p2=v[-1]))
        p=p1
    assert max(abs(Q-S-entropy(c)+entropy(p)))<5e-13
    return p,Q,S,trace


def smooth_solution(times,r,w,order,trace=False):
    """Uniform shift averaging. Split all kinks before Gauss quadrature."""
    # In forward time average shifted copies with equilibrium holds at either end.
    T=times[-1]+w
    levels=np.r_[c,np.where(np.arange(len(times)-1)%2,c,a),b]
    def command(t):
        # Integrate the piecewise-constant gate from t-w to t.
        return c+np.dot(np.clip((t[:,None]-times[None,:])/w,0,1),np.diff(levels))
    edges=np.unique(np.r_[times,times+w])
    uu=command(edges)
    assert min(uu)>=a-1.e-12 and max(uu)<=c+1.e-12
    p=np.full(r.shape,c)
    Q=np.zeros_like(p)
    S=np.zeros_like(p)
    path=[]
    gx,gw=roots_legendre(order)
    for t0,t1,u0,u1 in zip(edges,edges[1:],uu,uu[1:]):
        dt=t1-t0
        slope=(u1-u0)/dt
        def vals(x):
            E=-np.expm1(-r*x[:,None])
            U=u0+slope*x[:,None]
            dp=r*(u0-p)*(1-E)+slope*E
            return U,U-dp/r,dp
        # Gauss nodes on subintervals no longer than two time units.
        m=max(1,int(np.ceil(dt/2)))
        xx=((np.arange(m)[:,None]+.5*(1+gx))/m*dt).ravel()
        wt=np.tile(.5*gw*dt/m,m)
        U,P,V=vals(xx)
        assert min(P.ravel())>a-1.e-12 and max(P.ravel())<c+1.e-12
        Q+=wt@(logit(U)*V)
        S+=wt@((logit(U)-logit(P))*V)
        if trace:
            grid=np.linspace(0,dt,50)
            U,P,V=vals(grid)
            path.extend(dict(t=t0+x,u=u[0],p1=v[0],p2=v[-1]) for x,u,v in zip(grid,U,P))
        p=vals(np.array([dt]))[1][0]
    err=max(abs(Q-S-entropy(c)+entropy(p)))
    return p,Q,S,err,path


def check_ode(times,r,w):
    """Adaptive integration of the nonautonomous ODE for a separate comparison."""
    levels=np.r_[c,np.where(np.arange(len(times)-1)%2,c,a),b]
    edges=np.unique(np.r_[times,times+w])
    y=np.r_[np.full_like(r,c),np.zeros_like(r)]
    for t0,t1 in zip(edges,edges[1:]):
        def fun(t,y):
            u=c+np.diff(levels)@np.clip((t-times)/w,0,1)
            vel=r*(u-y[:len(r)])
            return np.r_[vel,vel*logit(u)]
        sol=solve_ivp(fun,(t0,t1),y,method='DOP853',rtol=3.e-12,atol=5.e-14)
        assert sol.success
        y=sol.y[:,-1]
    return y[:len(r)],y[len(r):]


def sequence():
    rows=[]; pulses=[]; costs=[]; err_ode=[]; maxerr=0.
    for n in (2,3,4,6,8,12,16,24,32,48,64,96,128,192,256):
        m=n-1
        z,k,res,cond=roots(n,m)
        r=1.+np.arange(n)/m
        D=2*sum(1/r)
        L=(2*sum(r**-3))**(1/3)
        T=-m*np.log(z[0])
        t=np.r_[T+m*np.log(z),T]
        t[0]=0
        assert np.min(np.diff(t))>0
        pulses.extend(dict(n=n,i=i,z=zz,t=tt,u=c if i%2 else a)
                      for i,(zz,tt) in enumerate(zip(z,t)))
        p0,Q0,S0,path=step_solution(t,r)
        if n==8:save('fast_trace',path)
        if n==2:
            assert abs(T-log(4))<1.e-14
            assert abs(Q0.mean()-14/45*log(9))<1.e-14
        p,Q,S,err,path=smooth_solution(t,r,L,24,n==8)
        if n==8:save('slow_trace',path)
        p1,Q1,S1,err1,_=smooth_solution(t,r,L,14)
        cross=max(max(abs(Q-Q1)),max(abs(S-S1)))
        ep=max(max(abs(p-b)),max(abs(p0-b)))
        if n in (2,4,8,16,32):
            pp,qq=check_ode(t,r,L)
            err_ode.append(max(max(abs(qq-Q)),max(abs(pp-p))))
        maxerr=max(maxerr,err,cross,ep,err1)
        costs.extend(dict(n=n,r=rr,p_fast=pf,p_smooth=ps,Q_fast=qf,Q_smooth=qs,
                          S_fast=sf,S_smooth=ss) for rr,pf,ps,qf,qs,sf,ss in zip(r,p0,p,Q0,Q,S0,S))
        rows.append(dict(n=n,D=D,L=L,T=T,offset=(T-D)/L,iterations=k,jacobian_cond=cond,
                         scaled_residual=res,max_endpoint=ep,gauss_difference=cross,heat_identity=err,
                         mean_S_fast=S0.mean(),mean_S_smooth=S.mean(),mean_Q_fast=Q0.mean(),
                         mean_Q_smooth=Q.mean(),fast_per_n=S0.mean()/n,slow_times_L=S.mean()*L))
        print(n,T,S0.mean(),S.mean(),ep,flush=True)
    assert maxerr<2e-10 and max(err_ode)<1.e-10
    save('size_scan',rows)
    save('grid_pulses',pulses)
    save('by_rate',costs)
    return dict(cases=len(rows),rates=len(costs),max_error=maxerr,ode_comparisons=err_ode,
                max_scaled_residual=max(row['scaled_residual'] for row in rows))


def smoother(times,r,w,order,trace=False):
    """C-infinity averaging kernel. H(t)=P(shift<=t) with all derivatives zero at both ends."""
    from scipy.special import expit
    levels=np.r_[c,np.where(np.arange(len(times)-1)%2,c,a),b]
    drops=np.diff(levels)
    def gate(t):
        v=np.clip((t[:,None]-times)/w,1e-12,1.-1e-12)
        return c+expit(.5*(1/(1-v)-1/v))@drops
    # Spectral integration on each panel. Reconstruct u with Gauss interpolation.
    # Propagate the initial value and its Volterra integral using a local collocation solve.
    gx,gw=roots_legendre(order)
    x=(1+gx)/2
    from numpy.polynomial.legendre import legvander
    V=legvander(gx,order)
    M=np.empty_like(V[:,:order])
    M[:,0]=x
    for j in range(1,order):
        M[:,j]=.5*(V[:,j+1]-V[:,j-1])/(2*j+1)
    M=M@np.linalg.inv(V[:,:order])
    T=times[-1]+w
    m=int(np.ceil(T/min(1.25,w/14.)))
    h=T/m
    H=np.linalg.inv(np.eye(order)+r[:,None,None]*h*M)
    tmesh=h*(np.arange(m)[:,None]+x)
    umesh=gate(tmesh.ravel()).reshape(m,order)
    assert np.min(umesh)>a-1e-12 and np.max(umesh)<c+1e-12
    p=np.full(r.shape,c);Q=np.zeros_like(p);S=np.zeros_like(p)
    path=[]
    for t,uu in zip(tmesh,umesh):
        v=np.einsum('ijk,ik->ij',H,r[:,None]*(uu[None,:]-p[:,None]))
        pp=uu[None,:]-v/r[:,None]
        assert np.min(pp)>a-1.e-10 and np.max(pp)<c+1.e-10
        lu=logit(uu)
        Q+=.5*h*v@(gw*lu)
        S+=.5*h*(v*(lu-logit(pp)))@gw
        if trace:
            path.extend(dict(t=tt,u=vv,p1=p1,p2=p2) for tt,vv,p1,p2 in zip(t,uu,pp[0],pp[-1]))
        p+=.5*h*(v@gw)
    if trace:
        path=[dict(t=0.,u=c,p1=c,p2=c)]+path+[dict(t=T,u=b,p1=p[0],p2=p[-1])]
    err=max(abs(Q-S-entropy(c)+entropy(p)))
    return p,Q,S,err,path


def test_kernels():
    cases=[];costs=[]
    with open('grid_pulses.csv',encoding='utf-8') as f:
        starts=list(csv.DictReader(f))
    with open('size_scan.csv',encoding='utf-8') as f:
        base={int(row['n']):row for row in csv.DictReader(f)}
    for n in (2,3,4,6,8,12,16,24,32,48,64,96,128,192,256):
        times=np.array([float(row['t']) for row in starts if int(row['n'])==n]+[float(base[n]['T'])])
        r=np.linspace(1,2,n)
        L=float(base[n]['L'])
        w=8*L
        p,Q,S,err,path=smoother(times,r,w,22,n==8)
        p1,Q1,S1,err1,_=smoother(times,r,w,14)
        pc,Qc,Sc,errc,_=smooth_solution(times,r,w,22)
        ep=max(abs(p-b));cross=max(max(abs(Q-Q1)),max(abs(S-S1)))
        print('C-infty',n,S.mean(),S.mean()*L,'uniform',Sc.mean(),'drift',ep,cross,flush=True)
        assert max(err,err1,errc,ep,cross,max(abs(pc-b)))<5e-10
        cases.append(dict(n=n,width=w,wave_time=times[-1]+w,mean_S=S.mean(),mean_Q=Q.mean(),
                          times_L=S.mean()*L,uniform=Sc.mean(),max_endpoint=ep,two_orders=cross,
                          entropy_balance=err))
        costs.extend(dict(n=n,r=rr,p=pp,Q=qq,S=ss,uniform_p=pr,uniform_Q=qr,uniform_S=sr)
                     for rr,pp,qq,ss,pr,qr,sr in zip(r,p,Q,S,pc,Qc,Sc))
        if n==8:save('compact_trace',path)
    save('kernel_scan',cases)
    save('kernel_by_rate',costs)
    return dict(max_endpoint=max(t['max_endpoint'] for t in cases),
                order_check=max(t['two_orders'] for t in cases),max_balance=max(t['entropy_balance'] for t in cases))



def solve_band(n,verbose=False):
    mp.mp.dps=70+4*n
    z=roots(n,max(1,n-1))[0]
    a,b,c=mp.mpf('.1'),mp.mpf('.3'),mp.mpf('.5')
    s=[-mp.log(v)*max(1,n-1) for v in z] # forward order, decreasing
    q=[1/float(t) for t in ellipj(np.linspace(0,ellipk(.75),n+1),.75)[2]]
    q[0]=1.;q[-1]=2.
    q=list(map(mp.mpf,q))
    sign=[(-1)**i for i in range(n)]
    tau=n*mp.pi*mp.ellipk(.25)/mp.ellipk(.75)
    e0=mp.exp(-tau)
    eps=e0
    def solve_zeros(q,s):
        q=[mp.mpf(float(x)) for x in q]
        for k in range(25):
            f=mp.matrix(n,1);J=mp.matrix(n,n)
            for i,r in enumerate(q):
                E=[sign[j]*mp.exp(-r*ss)*(c-a) for j,ss in enumerate(s)]
                f[i]=c-b-(c-a)*(n%2)+sum(E)
                for j in range(n):
                    J[i,j]=-r*E[j]
            if verbose:print('z',k,float(mp.norm(f,mp.inf)))
            if mp.norm(f,mp.inf)<e0*mp.mpf('1e-35'):break
            ds=mp.lu_solve(J,f)
            div=1
            while True:
                S=[u-v/div for u,v in zip(s,ds)]
                if min(S[i]-S[i+1] for i in range(n-1))>0 and S[-1]>0:break
                div*=2
                assert div<1e7
            s=S
        return s
    if n>1:s=solve_zeros([1/float(t) for t in ellipj((np.arange(n)+.5)*ellipk(.75)/n,.75)[2]],s)
    for k in range(28):
        f=mp.matrix(2*n,1);J=mp.matrix(2*n,2*n)
        for i,r in enumerate(q):
            E=[sign[j]*mp.exp(-r*ss)*(c-a) for j,ss in enumerate(s)]
            f[i]=c-b-(c-a)*(n%2)+sum(E)-eps*(-1)**i
            for j in range(n):J[i,j]=-r*E[j]
            J[i,n]=-(-1)**i
            if i in (0,n):continue
            der=-sum(x*y for x,y in zip(s,E))
            f[n+i]=der
            J[i,n+i]=der
            J[n+i,n+i]=sum(x*x*y for x,y in zip(s,E))
            for j in range(n):J[n+i,j]=(r*s[j]-1)*E[j]
        if verbose:print('g',k,float(eps),float(mp.norm(f,mp.inf)))
        if mp.norm(f,mp.inf)<e0*mp.mpf('1e-43'):break
        dv=mp.lu_solve(J,f)
        div=1
        while True:
            S=[u-dv[i]/div for i,u in enumerate(s)]
            Q=[q[0]]+[q[i]-dv[n+i]/div for i in range(1,n)]+[q[-1]]
            if (n==1 or min(S[i]-S[i+1] for i in range(n-1))>0) and S[-1]>0 and min(Q[i+1]-Q[i] for i in range(n))>0:break
            div*=2
            assert div<1e7
        s=S;q=Q;eps-=dv[n]/div
    assert eps>0 and mp.norm(f,mp.inf)<e0*mp.mpf('1.e-40')
    return s,q,eps,k

def continuum():
    from band_certify import certify
    field=[];records=[];scans=[]
    for n in range(1,17):
        s,r,e,k=solve_band(n)
        # Pin the n-1 internal switches using n of the n+1 extrema.
        M=mp.matrix([[v*mp.exp(-v*x) for v in r[:-1]] for x in s[1:]]+[[(-1)**j for j in range(n)]])
        weights=list(mp.lu_solve(M,mp.matrix([0]*(n-1)+[1])))+[mp.mpf(0)]
        def decimal(x):
            return mp.nstr(x,54)
        records.append(dict(switches=list(map(decimal,s)),rates=list(map(decimal,r)),
                            alpha=list(map(decimal,weights))))
        if n in (2,4,8):
            for j in range(801):
                q=mp.mpf(1)+mp.mpf(j)/800
                delta=mp.mpf('.2')+mp.mpf('.4')*(sum((-1)**i*mp.exp(-q*x) for i,x in enumerate(s))-n%2)
                field.append(dict(n=n,r=float(q),error=float(delta),normalized=float(delta/e)))
        scans.append(dict(n=n,T=decimal(s[0]),candidate=decimal(e),log_inverse=decimal(-mp.log(e)),
                          T_over_log=decimal(-s[0]/mp.log(e)),steps=k))
    save('equioscillation',field)
    Path('band_pulses.json').write_text(json.dumps(records,indent=1)+'\n',encoding='utf8',newline='\n')
    rows=certify()
    for row,scan in zip(rows,scans):
        lo,hi=F(row['lower']),F(row['upper'])
        assert lo<=F(scan['candidate'])<=hi
        scan.update(approx_lower=float(lo),approx_upper=float(hi))
    save('band_scan',scans)
    return dict(whole_band_count=len(rows),relative_width_up_1e14=max(x['relative_width_up_1e14'] for x in rows),
                leading_delay_coefficient=1/ellipk(.25))


def close_pairs():
    mp.mp.dps=80
    c=mp.mpf('.5')
    out=[]
    for power in (0,1,2,3,4,6,8,10,12,18,24):
        gap=mp.mpf(10)**(-power)
        r=1+gap
        def goal(x):
            return ((x+c)**r-x**r-c)/gap
        x=mp.findroot(goal,(mp.mpf('.01'),mp.mpf('.4')))
        y=x+c
        assert 0<x<y<1 and abs(goal(x))<mp.mpf('1e-50')
        out.append(dict(gap=mp.nstr(gap,30),T=mp.nstr(-mp.log(x),30),switch=mp.nstr(mp.log(y/x),30)))
    save('nearby',out)
    x=mp.findroot(lambda x:(x+c)*mp.log(x+c)-x*mp.log(x),(.1,.2))
    return dict(coalescing_limit=mp.nstr(-mp.log(x),30),single_rate_limit=log(2))



def check_pulse_data():
    # A direct time recurrence that does not use the rational dual.
    records=json.loads(Path('pulses.json').read_text(encoding='utf8'))
    with open('heat_bounds.csv',encoding='utf-8') as f:
        bounds=list(csv.DictReader(f))
    out=[]
    for rec,bound in zip(records,bounds,strict=True):
        w=np.array([float(F(v)) for v in rec['u']])
        t=np.log(rec['m']*np.array([float(F(v)) for v in rec['z']]))
        p=np.array([c,c]);Q=p*0;S=p*0
        rows=[]
        for j,(u,dt) in enumerate(zip(w,np.diff(t))):
            rows.append(dict(t=t[j],u=u,p1=p[0],p2=p[1]))
            new=p+(u-p)*(-np.expm1(-dt*np.array([1.,2.])))
            Q+=logit(u)*(new-p)
            S+=entropy(new)-entropy(p)+logit(u)*(new-p)
            p=new
        rows.append(dict(t=t[-1],u=w[-1],p1=p[0],p2=p[1]))
        if rec['m']==8:save('heat_trace',rows)
        assert float(bound['lower'])<Q.mean()<=float(bound['upper'])+1e-14
        assert max(abs(p-b))<1e-13
        assert max(abs(Q-S-entropy(c)+entropy(b)))<1e-13
        out.append(dict(m=rec['m'],max_error=max(abs(p-b)),Q=Q.mean(),S=S.mean()))
    return out


if __name__=='__main__':
    reports=dict(python=platform.python_version(),scipy=scipy.__version__,numpy=np.__version__,
                 mpmath=mp.__version__,seed=None,exact=exact_examples(),nearby=close_pairs())
    generate()
    reports['heat']=check_pulse_data()
    reports['grid']=sequence()
    reports['kernels']=test_kernels()
    reports['band']=continuum()
    Path('checks.json').write_text(json.dumps(reports,indent=2)+'\n',encoding='utf-8',newline='\n')
    print('Verified all examples.')
