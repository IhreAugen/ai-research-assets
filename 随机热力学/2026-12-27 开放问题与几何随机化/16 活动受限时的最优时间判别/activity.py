"""Activity-limited discrimination of time's arrow.

Run python activity.py --plot with NumPy, SciPy and Matplotlib. All computations
are deterministic, double precision, and CPU only. The optimization certificate
uses an analytic tangent on the continuum. Floating-point error is NOT enclosed.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key] = '1'

from pathlib import Path
import json
import csv
import argparse
import numpy as np
from scipy.fft import rfft, irfft, next_fast_len
from scipy.linalg import solve
from scipy.special import ive
from scipy.stats import poisson
from circle import bounds

BASE = Path(__file__).resolve().parent


def h(t):
    return 2*t*np.tanh(t)


def s(t):
    return 1/np.cosh(t)


def homogeneous(x,v):
    """Skellam expansion of B and of H(direction | movie) in nats."""
    z = x*s(v)
    j = np.arange(int(poisson.isf(1e-16,z)) + 12)
    r = j*v
    q = ive(j,z)*(1+(j != 0).astype(float))*np.exp(-x+z-r)
    # exp(r) cosh(r)[log(2 cosh r)-r tanh r] without cancellation.
    d = np.exp(-2*r)
    k = r + .5*(1+d)*np.divide(np.log1p(d),d,out=np.ones_like(r),where=d>0)
    return q.sum(), q@k


class Grid:
    def __init__(self,x,v,n,limit=3.,size=None):
        self.x, self.v, self.n = x, v, n
        self.m, self.dt = h(v), v/n
        self.j = int(np.ceil(max(limit, 1.55*v)/self.dt))
        self.t = np.arange(self.j+1)*self.dt
        self.z, self.r = h(self.t), s(self.t)
        self.cut = int(poisson.isf(1e-15,x))+2
        self.N = size or 2*next_fast_len(int(np.ceil(.5*((self.cut+2)*self.j+37/self.dt))))
        self.u = np.arange(self.N//2+1)*(np.pi/self.N)
        den = (-np.expm1(-self.dt))**2 + 4*np.exp(-self.dt)*np.sin(self.u)**2
        self.g = -np.expm1(-2*self.dt)/den
        self.zeros = np.zeros(self.N)
        self.winding = np.arange(self.N//2+1)
        self.calls = 0

    def fourier(self,w,with_entropy=False):
        """K_j/B are normalized cosine coefficients of the tilted Cauchy density."""
        self.calls += 1
        a = w*self.r
        self.zeros[:len(w)] = a
        phase = rfft(self.zeros).real
        q = np.exp(self.x*(phase-a.sum()))
        S = irfft(self.g*q, n=self.N)[:2*len(w)-1]
        logB = self.x*(a.sum()-1.) + np.log(S[0])
        if not with_entropy:
            return logB, S/S[0], S[0]
        # Periodic images of the normalized compound Poisson law.
        p = irfft(q, n=self.N)[:self.N//2+1]
        p[1:-1] *= 2
        a = self.dt*self.winding
        d = np.exp(-2*a)
        f = a+.5*(1+d)*np.divide(np.log1p(d),d,out=np.ones_like(a),where=d>0)
        ent = p@(np.exp(-a)*f)*np.exp(self.x*(phase[0]-1))
        return logB, ent

    def new_weights(self,S,w,d,K):
        """Equality-constrained Newton update using the positive definite Hessian of B."""
        while True:
            r = self.r[S]
            z = self.z[S]-self.m
            H = .5*self.x*(K[np.add.outer(S,S)] + K[np.abs(np.subtract.outer(S,S))])
            H *= np.outer(r,r)
            C = np.column_stack((np.ones(len(S)),z))
            eff = d[S].copy()
            lost = np.setdiff1d(np.flatnonzero(w),S,assume_unique=True)
            if lost.size:
                H0 = .5*self.x*(K[np.add.outer(S,lost)]+K[np.abs(np.subtract.outer(S,lost))])
                eff -= r*(H0@(self.r[lost]*w[lost]))
            R = solve(H,np.column_stack((C,eff)),assume_a='pos',check_finite=False)
            G, b = R[:,:2], R[:,2]
            rhs = np.array([1.,0.])-C.T@w[S]
            dual = solve(C.T@G,-C.T@b-rhs,assume_a='sym',check_finite=False)
            new = w[S]-b-G@dual
            # correct cancellation in constraints by an orthogonal correction
            new += C@solve(C.T@C,[1.-new.sum(),-z@new],assume_a='pos')
            if min(new) >= 0:
                W = np.zeros_like(w)
                W[S] = new
                return W, dual
            remove = new<0
            if not (z[~remove].min() < 0 < z[~remove].max()):
                remove[:] = False
                remove[np.argmin(new)] = True
            S = S[~remove]

    def seed(self):
        w = self.t*0.
        off = min(self.n//4, max(1,round(self.x*self.n*.1)))
        a,b = self.n-off, self.n+off
        w[a] = (self.z[b]-self.m)/(self.z[b]-self.z[a])
        w[b] = 1-w[a]
        return w

    def run(self,w=None,verbose=False,tol=4e-11):
        w = self.seed() if w is None else w.copy()
        for _ in range(120):
            logB,K,B0 = self.fourier(w)
            d = K[:len(w)]*self.r
            S = np.flatnonzero(w)
            W, l = self.new_weights(S,w,d,K)
            slack = d+l[0]+l[1]*(self.z-self.m)
            gap = d@w-np.min(d+l[1]*(self.z-self.m))
            if verbose:
                print(_,f'{logB:.12g}',len(S),l,f'gap={gap:.2g}',flush=True)
            if gap <= tol and l[1] > 0:
                return w,l[1],gap,logB
            # Add the most violated local minima, and the odd points of a refined grid.
            if np.max(np.abs(W-w)) < 1.e-5 or (w@d-W@d < 1.e-6):
                pick = ((slack < -tol*.4)&(slack <= np.r_[np.inf,slack[:-1]])
                        &(slack <= np.r_[slack[1:],np.inf]))
                grow = np.union1d(S,np.flatnonzero(pick))
                if len(grow)>len(S):
                    W,l = self.new_weights(grow,w,d,K)
            decline = self.x*d@(W-w)
            for k in range(26):
                ww = (1-2.**(-k))*w+2.**(-k)*W
                if self.fourier(ww)[0] <= logB+.1*2.**(-k)*decline+2.e-14:
                    w = ww
                    break
            else:
                raise ArithmeticError('Newton line search did not decrease the objective')
        raise ArithmeticError('grid solver did not converge')

    def estimate(self,w,lam,logB):
        """Continuum dual bound and two checks of grid aliasing."""
        X = Grid(self.x,self.v,self.n,limit=self.t[-1]-self.dt*.1,size=2*self.N)
        val,K,B0 = X.fourier(w)
        assert len(w)==len(X.r)
        d = K[:len(w)]*self.r
        # Linear interpolation in tanh(t) on each grid interval is exact
        # for d, up to the periodic image error bounded below.
        z = self.z-self.m
        chord = lam*self.dt**2*np.exp(4*self.dt)/2
        lower = min(np.min(d+lam*z)-chord,lam*z[-1])
        cut = self.cut
        u = (self.N-(cut+2)*self.j)*self.dt
        z0 = np.exp(-self.N*self.dt)
        alias = ((1+z0)*poisson.sf(cut,self.x)+2*np.exp(-u))/(1-z0)
        gap = self.x*(d@w-lower + 4*alias/(B0-alias))
        e = abs(w@self.z-self.m)
        assert e<1e-11 and abs(w.sum()-1)<1e-11 and min(w)>=0
        assert abs(val-logB)<1e-10
        one = np.eye(1,len(w),self.n)[0]
        bh,hh = homogeneous(self.x,self.v)
        l0,h0 = self.fourier(one,True)
        _,hw = self.fourier(w,True)
        assert abs(l0-np.log(bh))<1e-10 and abs(h0/hh-1)<1e-10
        assert hw > hh and val < np.log(bh)
        S = np.flatnonzero(w>1e-10)
        return dict(x=self.x,v=self.v,m=self.m,n=self.n,grid_spacing=self.dt,
                    evaluation_points=self.N,alias_bound=alias,logB=val,
                    log_gap=gap, B=np.exp(val), B_lower=np.exp(val-gap),
                    homogeneous_B=bh, conditional_entropy=hw, homogeneous_H=hh,
                    relative_saving=1-np.exp(val)/bh, constraint_error=e,
                    n_live=len(S),left=self.t[S[0]],right=self.t[S[-1]],
                    grid_components=1+int(np.sum(np.diff(S)>1)),
                    dual=lam, grid_double_change=abs(val-logB),
                    independent_log_error=abs(l0-np.log(bh)))


def five_state(x,v=1.):
    """Strengths 4v/5 and 6v/5, displacements 1 and 2 on a five-state ring."""
    G = Grid(x,v,5)
    w = np.zeros_like(G.t)
    w[4] = (h(1.2*v)-G.m)/(h(1.2*v)-h(.8*v))
    w[6] = 1-w[4]
    assert abs(w@G.z-G.m)<1.e-13
    l,H = G.fourier(w,True)
    b0,h0 = homogeneous(x,v)
    return dict(x=x,prob_low=w[4],B5=np.exp(l),H5=H,B0=b0,H0=h0,
                relative_saving=1-np.exp(l)/b0, conditional_entropy_increase=H-h0)


def solve_grid(x,v,n,verbose=False):
    # On too coarse a grid the unique optimal support can consist of a
    # single grid point. Start with a resolved short-time spreading scale.
    d = np.tanh(v)+v*s(v)**2
    start = min(n,2**int(np.ceil(np.log2(max(32.,5*v/(x*d))))))
    w = None
    while True:
        gr = Grid(x,v,start,limit=max(2.5,2.5*v))
        if w is not None:
            ww = np.zeros_like(gr.t)
            ww[np.flatnonzero(w)*2] = w[w>0]
            w = ww
        w,lam,gap,val = gr.run(w,verbose)
        if start==n: break
        start *= 2
        assert start<=n
    item = gr.estimate(w,lam,val)
    return gr,w,item


def independent_check(x=4.,cap=32):
    test = five_state(x)
    w = test['prob_low']
    a = np.zeros(13)
    for k,r in ((4,w),(6,1-w)):
        a[6+k]=r*.5*(1+np.tanh(k/5))
        a[6-k]=r*.5*(1-np.tanh(k/5))
    G = np.ones(1)
    B, H = 0.,0.
    for n in range(cap+1):
        k = np.arange(-6*n,6*n+1)
        mass = poisson.pmf(n,x)
        B += mass*(2*G[k<0].sum()+G[6*n])
        # For the conditional entropy take the true log-loss under forward playback.
        H += mass*(G@np.logaddexp(0.,-2*k/5))
        G = np.convolve(G,a)
    tail = poisson.sf(cap,x)
    assert abs(B-test['B5']) < 1e-13+tail and abs(H-test['H5']) < 1e-13+tail
    test.update(sum_B=B,sum_H=H,poisson_cap=cap,tail_bound=tail)
    return test


def experiment():
    profile = {}
    grid = []
    for x in (.03125,.0625,.125,.25,.5,.75,1.,1.25,1.5,2.,2.5,3.,3.5,4.,5.,6.,7.,8.,9.,10.,11.,12.,14.,16.):
        n=1024 if x in (.03125,.0625,.125,.25,.5,1.,2.,4.,8.,12.) else 256
        G,w,t=solve_grid(x,1.,n)
        if x in (.5,2.,4.,8.):
            ids=np.flatnonzero(w>0)
            profile[x]=np.stack((G.t[ids],w[ids],w[ids]/G.dt),axis=1)
        grid.append(t)
        print('x=%7.4f   B=%.9g   log gap < %.3g'%(x,t['B'],t['log_gap']),flush=True)
    five=[five_state(z) for z in np.linspace(.05,16,160)]
    circle=[bounds(v,1024 if v in (.5,1.,2.,8.,12.) else 512)
            for v in (.5,.75,1.,1.25,1.5,1.75,2.,2.25,2.5,2.75,3.,3.5,4.,4.5,5.,5.5,6.,7.,8.,9.,10.,11.,12.)]
    data=dict(finite=grid,comparison=independent_check(),long_movie=circle)
    (BASE/'activity_checks.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf8')
    with (BASE/'strengths.csv').open('w',encoding='utf8',newline='') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow(['mean_jump_count','half_jump_entropy','probability_mass','density_estimate'])
        for x,rows in profile.items():
            for row in rows: wr.writerow([x,*row])
    return grid,five,profile,circle


def plot(grid,five,profile,circle):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({'pdf.fonttype':42,'font.size':8,'axes.spines.right':False,
                         'axes.spines.top':False,'axes.labelsize':8.5, 'axes.titlepad':6,
                         'axes.titleweight':'bold','axes.titlesize':8.8,'xtick.labelsize':7.5,
                         'ytick.labelsize':7.5,'legend.fontsize':7.25,'axes.linewidth':.8})
    teal,red,navy,orange = '#007972','#B13F28','#284771','#D18417'
    fig,ax = plt.subplots(1,3,figsize=(7.1,2.48),layout='constrained',
                          gridspec_kw=dict(width_ratios=[1.11,1.,1.0]))
    A,B,C = ax
    A.set_title('(a)  Step strengths',loc='left')
    for x,col in [(2.,teal),(.5,navy),(8.,red)]:
        t,p,y = profile[x].T
        A.plot(t[1:-1],y[1:-1],c=col,lw=1.45,label=r'$x=%g$'%x)
        A.vlines([t[0],t[-1]],[0.,0.],[y[1],y[-2]],color=col,lw=.8,ls=':')
    A.axvline(1.,c='#333333',ls='--',lw=.7,zorder=-1)
    A.set(xlabel=r'Half jump entropy $t$',ylabel=r'Density of $t$',xlim=(.61,1.29))
    A.set_ylim(0,None)
    A.legend(frameon=False,loc='upper left',handlelength=1.2,borderpad=0)
    B.set_title('(b)  Fewer errors',loc='left')
    B.axhline(0.,color='#606770',lw=.75)
    B.plot([p['x'] for p in grid],[100*p['relative_saving'] for p in grid],
           'o-',c=teal,ms=2.2,lw=1.4,label='Optimized')
    B.plot([p['x'] for p in five],[100*p['relative_saving'] for p in five],
           '--',c=red,lw=1.5,label='Five states')
    B.set(xlim=(0,16),xlabel=r'Mean jumps $x$',ylabel=r'Error reduction (%)',ylim=(-1,6.8))
    B.set_xticks([0,4,8,12,16])
    B.text(7.5,4.91,'Optimized',color=teal,fontsize=7.8)
    B.text(3.2,1.12,'Five states',color=red,fontsize=7.8)
    C.set_title('(c)  Long movies',loc='left')
    C.axhline(2/np.e,color=red,ls='--',lw=1.1)
    C.plot([0]+[p['m'] for p in circle],[1]+[.5*(p['upper']+p['lower']) for p in circle],
           'o-',ms=2.2,c=navy,lw=1.4)
    C.text(2.,.708,r'$2/\mathrm{e}$',color=red,fontsize=8.5)
    C.set(xlabel=r'Mean entropy per jump $m$',ylabel='Optimal / equal-step error',
          xlim=(0,24.3),ylim=(.69,1.02))
    C.set_xticks([0,6,12,18,24])
    for a in ax:
        a.tick_params(length=2.5,pad=2)
        a.grid(axis='y',lw=.55,c='#DAE2E5')
        a.set_axisbelow(True)
    for ext in ('pdf','png'):
        fig.savefig(BASE/('optimal_activity.'+ext),dpi=260,bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--plot',action='store_true')
    args=p.parse_args()
    results=experiment()
    if args.plot:plot(*results)
