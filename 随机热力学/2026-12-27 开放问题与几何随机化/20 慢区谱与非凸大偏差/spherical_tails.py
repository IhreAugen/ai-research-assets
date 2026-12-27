"""Independent estimate of finite entropy tails for the S^1 x S^3 diffusion.

Run with the same Python packages as figures.py. No random samples or downloads.
The smooth radial measures are approximated by equally weighted, concentric
local-time shells. Matrix exponential inversion is repeated with new quadrature
orders and contours. This is a numerical check without certified total error.
"""
import os
for _name in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[_name]="1"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
from pathlib import Path
import numpy as np,math,csv
from scipy import special,linalg,integrate
from functools import lru_cache
BASE=Path(__file__).resolve().parent

@lru_cache(None)
def shell_quantiles(n):
    xx=np.linspace(-1,1,100001)
    ff=np.zeros_like(xx)
    ff[1:-1]=np.exp(-1/(1-xx[1:-1]**2))
    cc=integrate.cumulative_simpson(ff,x=xx,initial=0)
    quantiles=np.interp((np.arange(n)+.5)/n,cc/cc[-1],xx)
    return quantiles

def transforms(tau,y=.125,k=.2,alpha=.01,n=12,ng=12,sigma=4.):
    a=1/tau
    delta=a
    w=np.exp(-alpha*tau)
    w0=1-delta-w
    assert w0>0
    T=tau/a
    s=y*T
    nodes,weights=special.roots_hermitenorm(ng)
    steps=nodes/np.sqrt(2*sigma*T)
    snew=T*(np.sqrt(y+steps**2)-steps)**2
    samples=np.r_[s,snew]
    threshold=T-delta*samples
    assert min(threshold)>0
    weights=weights/np.sqrt(2*np.pi)
    xx=shell_quantiles(n)
    p=np.pi
    rn=(p/2)*a*w0*(1+a*xx)
    rs=(p/2)*a*w*2*k*(1+a*xx[::-1])
    gaps=np.r_[rn[0],np.diff(rn),p-rn[-1]-rs[0],-np.diff(rs),rs[-1]]
    sinrow=np.sin(np.r_[rn,rs])
    rootW=np.sqrt(np.repeat([w0/n,w/n],n))
    u=sinrow/(rootW*np.sqrt(p))
    d0=u*u
    b0=-u[:-1]*u[1:]
    # Reduced Dirichlet-to-Neumann matrix of the original-clock resolvent.
    def eval_one(lam,verify=False):
        om=np.sqrt(2*complex(lam)-1)
        ct=om/np.tanh(om*gaps)
        di=d0*(ct[1:]+ct[:-1])
        off=b0*om/np.sinh(om*gaps[1:-1])
        H=np.diag(di)+np.diag(off,1)+np.diag(off,-1)
        if verify:
            # Independently construct the full radial Green kernel,
            # preserving tiny distances to the south pole.
            r=np.r_[rn,rs]
            left=np.r_[np.ones(n,dtype=bool),np.zeros(n,dtype=bool)]
            diff=left[:,None]^left[None,:]
            pp=np.minimum(r[:,None],r[None,:])
            qq=np.maximum(r[:,None],r[None,:])
            behind=np.where(diff,qq,np.pi-qq)
            K=np.pi*np.sinh(om*pp)*np.sinh(om*behind)/(om*np.sinh(np.pi*om))
            scale=rootW/sinrow
            K*=scale[:,None]*scale[None,:]
            return np.linalg.norm(K@H-np.eye(2*n),ord=np.inf)
        ev,V=linalg.eig(H,check_finite=False)
        D=np.sum(V*V,axis=0)
        assert np.min(abs(D))>1e-5
        assert np.min(ev.real)>-1e-6
        coeff=(rootW@V)**2/D
        return np.exp(-np.outer(threshold,ev))@(coeff*(1+delta*ev/lam))/lam
    return eval_one,s,samples,weights

def invert_laplace(tau,y,k,alpha,n,m,shift,blocks,euler,ng):
    H,s,samples,gauss=transforms(tau,y,k,alpha,n,ng=ng)
    assert np.max(samples)<2*m*s
    gamma=shift/tau
    dt=np.pi/(m*s)
    pref=np.exp(gamma*samples)*dt/(2*np.pi)
    nlist=np.arange(0,m*(blocks+euler)+1)
    terms=np.array([H(gamma+1j*dt*i) for i in nlist])
    summands=2*np.real(np.exp(1j*dt*np.outer(nlist,samples))*terms)*pref
    summands[0]/=2
    partial=np.cumsum(summands,axis=0)[::m]
    weights=special.binom(euler,np.arange(euler+1))/2**euler
    p=weights@partial[blocks:]
    assert np.all(p>0)
    ps=float(gauss@p[1:])
    cond=np.sum(abs(summands[:,0]))/p[0]
    conds=np.abs(summands[:,1:]).sum(axis=0)@gauss/ps
    return -np.log(p[0])/tau,-np.log(ps)/tau,-math.log(np.expm1(2*gamma*m*s))-math.log(min(p[0],ps)),cond,conds

K=.15
ALPHA=.04
Y1=.03
YSTAR=(1-2*K-math.sqrt(2*ALPHA*(1-2*K)))**2
Y2=(1-2*(K+ALPHA))**2
YP=(Y1,YSTAR,Y2)

def target(y):
    jv=.5*(1-np.sqrt(y))**2
    return np.minimum(jv,K+ALPHA-K*y/(1-2*K))

def gap(v):
    return v[1]-v[0]-(YSTAR-Y1)*(v[2]-v[0])/(Y2-Y1)

def solve(t,y,grid=0):
    # Independent contour and truncation for grid 2.
    n=[16,8,16][grid]
    ng=[14,14,22][grid]
    shift=[.305,.305,.302][grid]
    m=max(2,math.ceil(.72/y))+(2 if grid==2 else 0)
    blocks=max(30,math.ceil(t/7))+(12 if grid==2 else 0)
    euler=38 if grid==2 else 30
    return invert_laplace(t,y,K,ALPHA,n,m,shift,blocks,euler,ng)

def main():
    data=[]; gaps=[]
    for tau in [120,180,240,300,360,420,480,540,600]:
        transform=transforms(tau,YSTAR,K,ALPHA,16)[0]
        check=max(transform((.305+1j*z)/tau,True) for z in [0,.47,2.2])
        assert check<2e-6
        out=[]
        for y in YP:
            j,js,wrap,cu,cs=solve(tau,y)
            j8,js8,_,_,_=solve(tau,y,1)
            j2,js2,_,_,_=solve(tau,y,2)
            assert wrap < -20 and max(cu,cs)<2e5
            assert abs(js-js2)<5e-7 and abs(js-js8)<2e-5
            row=dict(tau=tau,y=y,activity_cost=j,entropy_cost=js,
                asymptote=target(y),shell_shift=abs(js8-js),inversion_shift=abs(js2-js),
                log_relative_alias_bound=wrap,summation_condition=cs,
                radial_resolvent_residual=check)
            out.append(row); data.append(row)
        vals=[r["entropy_cost"] for r in out]
        ga=gap([r["activity_cost"] for r in out])
        gaps.append(dict(tau=tau,entropy_gap=gap(vals),activity_gap=ga,
                         limiting_gap=gap([target(y) for y in YP])))
        print("tau",tau,"entropy gaps",gap(vals),"target",gaps[-1]["limiting_gap"],
              flush=True)
    assert gaps[0]["entropy_gap"] < 0 and gaps[-1]["entropy_gap"] > .011
    print("Max radial, inversion shifts",max(r["shell_shift"] for r in data),
          max(r["inversion_shift"] for r in data))
    print("Max Green residual",max(r["radial_resolvent_residual"] for r in data))
    # A finer curve at a single horizon for the figure.
    curve=[]
    for y in sorted(set(YP+tuple(np.linspace(Y1,Y2,16)))):
        known=next((r for r in data if r["y"]==y and r["tau"]==600),None)
        val=known["entropy_cost"] if known else solve(600,y)[1]
        curve.append(dict(tau=600,y=y,entropy_cost=val,limiting_cost=target(y)))
    for name,rows in [("sphere_tails",data),("sphere_gap",gaps),("sphere_curve",curve)]:
        with (BASE/(name+".csv")).open("w",encoding="utf8",newline="") as f:
            writer=csv.DictWriter(f,fieldnames=list(rows[0]))
            writer.writeheader();writer.writerows(rows)
    return gaps,curve

if __name__=="__main__":
    main()
