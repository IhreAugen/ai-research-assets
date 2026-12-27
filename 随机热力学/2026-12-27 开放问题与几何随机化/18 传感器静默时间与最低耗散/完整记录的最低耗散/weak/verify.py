"""Independent CPU checks for the weak-driving binary-sensor manuscript.

Python 3.11+, NumPy, SciPy, mpmath. Add --plot for Matplotlib output.
The examples test the full matrix law to high precision. They illustrate the
analytical lower bound and the ordered limits. No data download or GPU.
"""
from pathlib import Path
import argparse
import json
from math import sqrt
import mpmath as mp
import numpy as np
from scipy.special import beta as beta_fn,betaincinv,betainc

ROOT=Path(__file__).resolve().parent
mp.mp.dps=80


def constants(g):
    h=2*g
    Gamma=(1+1/g)**2
    beta=(2-g)/(6*g)
    k=max(0.,3-sqrt(1+4*g))/(8*g)
    Ginf=8*g*k*k/3
    G3=max(0.,1-sqrt((1+g)/3))**2/(2*g)
    out=dict(Gamma=Gamma,beta=beta,kappa=k,infinity=Ginf,three=G3)
    if k:
        lam=1/k
        L=lam-4*g
        alpha=h/L
        B=sqrt(lam/L)
        M=g*B/(alpha*beta_fn(.5,alpha))
        K=k*k/3*(B*M**(1/3)*beta_fn(.5,1+alpha/3))**3
        out.update(lam=lam,L=L,alpha=alpha,B=B,K=K)
    return out


def tails(w):
    return np.cumsum(w[::-1])[::-1][1:]


def gain(x,p,g):
    """Finite variational value from exact one-dimensional tail equations."""
    c=constants(g)
    d=np.diff(x)
    M=2*g*tails(p*x)
    U=x*x-1.
    V=p@(U*U)
    assert min(d)>0 and min(M)>0 and min(p)>0
    assert abs(p.sum()-1)<1e-11 and abs(p@x)<1e-10 and abs(p@U)<1e-10
    grad=tails(p*U)/M
    dual=np.sum(d*M*grad**2)
    G=c['beta']*V-dual
    D=np.sum(M*d**3)
    residual=np.sum(M*d*(grad-c['kappa']*(x[1:]+x[:-1]))**2)
    assert abs(np.sum(M*d*(x[1:]+x[:-1])**2)-(8*g*(1+V)-D)/3)<2e-9
    if 0<g<2:
        assert abs(c['infinity']-G-c['kappa']**2*D/3-residual)<5e-10
    return float(G),float(D),float(residual)


def grid(n,g,uniform=False):
    """n gaps, n+1 levels. For plots use the limiting unregularized quantiles."""
    c=constants(g)
    a=c['alpha']/3+1
    z=np.linspace(0,1,n+1)
    y=2*z-1 if uniform else 2*betaincinv(a,a,z)-1
    y=(y-y[::-1])/2
    b=sqrt(c['lam']/(c['L']+2*g*(y[1]-y[0])))
    x=b*y
    d=np.diff(x)
    P=c['lam']-c['L']*x*x
    right=np.zeros(n+1)
    left=np.zeros(n+1)
    right[0]=left[-1]=2*g*b/d[0]
    right[1:-1]=(P[1:-1]-2*g*x[1:-1]*d[:-1])/(d[1:]*(d[1:]+d[:-1]))
    left[1:-1]=(P[1:-1]+2*g*x[1:-1]*d[1:])/(d[:-1]*(d[1:]+d[:-1]))
    assert min(right[:-1])>0 and min(left[1:])>0
    logp=np.r_[0,np.cumsum(np.log(right[:-1]/left[1:]))]
    p=np.exp(logp-logp.max())
    p=p/p.sum()
    def H(f):
        return left*np.r_[0,np.diff(f)]-right*np.r_[np.diff(f),0]
    assert np.max(abs(H(x)-2*g*x))<5e-8
    assert np.max(abs(H(x*x-1)-c['lam']*(x*x-1)))<5e-8
    G,D,r= gain(x,p,g)
    assert r<2e-12
    return x,p,float(n*n*c['kappa']**2*D/(3*c['K']))


def check_three(g):
    c=constants(g)
    R=sqrt(3/(1+g))
    x=np.array([-sqrt(R),0,sqrt(R)])
    p=np.array([.5/R,1-1/R,.5/R])
    G,_,_=gain(x,p,g)
    assert abs(G-c['three'])<2e-13
    return G


def standardized(x,w):
    z=[mp.mpf(str(a)) for a in x]
    p=[mp.mpf(str(a)) for a in w]
    p=[a/sum(p) for a in p]
    mean=sum(a*b for a,b in zip(z,p))
    sd=mp.sqrt(sum(b*(a-mean)**2 for a,b in zip(z,p)))
    return [(a-mean)/sd for a in z],p


def realization(x,p,d,g):
    """Construct and check the complete generator from the two linear flux laws."""
    n=len(x)
    s=mp.sqrt(1-d*d)
    Z=lambda a:sum(u*mp.exp(a*v) for u,v in zip(p,x))
    a=mp.findroot(lambda a:s*s*Z(a)*Z(-a)-1,(d/2,d*2))
    c=mp.log(Z(-a)/Z(a))/2
    b=[[s*mp.exp(sign*(a*y+c)) for y in x] for sign in (1,-1)]
    Q=mp.matrix(2*n)
    M=mp.matrix(2*n)
    for o in range(2):
        signs=b[o]
        opp=b[1-o]
        base=o*n
        last=J=mp.mpf(0)
        for i in range(n):
            Q[base+i,(1-o)*n+i]=M[base+i,(1-o)*n+i]=signs[i]
            J+=p[i]*(opp[i]-signs[i])
            weighted=p[i]*((signs[i]-1-g)**2-g*g+d*d)+last
            if i==n-1:
                assert abs(J)<mp.mpf('1e-65') and abs(weighted)<mp.mpf('1e-65')
                break
            gap=signs[i+1]-signs[i]
            A=weighted/gap
            B=A-J
            assert min(A,B)>0
            last=B*gap
            Q[base+i,base+i+1]=A/p[i]
            Q[base+i+1,base+i]=B/p[i+1]
    for i in range(2*n):
        Q[i,i]=-sum(Q[i,j] for j in range(2*n))
    ones=mp.matrix([1]*(2*n))
    bfull=mp.matrix(b[0]+b[1])
    stationary=mp.matrix([a/2 for a in p+p]).T
    residual=max(mp.norm(v,mp.inf) for v in (
        Q*ones,stationary*Q,M*ones-bfull,M*bfull-s*s*ones,
        Q*bfull+2*(1+g)*(bfull-ones)))
    for o in range(2):
        residual=max(residual,abs(sum(p[i]*b[o][i] for i in range(n))-1))
    assert residual<mp.mpf('1e-60')
    cost=mp.mpf(0)
    for i in range(2*n):
        for j in range(i):
            u=stationary[i]*Q[i,j]
            v=stationary[j]*Q[j,i]
            assert (u==0)==(v==0)
            if u>0:
                cost+=(u-v)*mp.log(u/v)
    four=2*d*(mp.atanh(d)+mp.atanh(d/g))
    return cost, four, (four-cost)/d**4, residual

def exact_cases():
    g0=mp.mpf(1)
    x0,p0,_=grid(8,1)
    R=mp.sqrt(mp.mpf(3)/2)
    samples=[('four',[-1,1],[1,1]),
             ('three levels',[-mp.sqrt(R),0,mp.sqrt(R)],[1,2*(R-1),1]),
             ('asymmetric',[-1.7,-.4,.3,1.4],[2,3,2,4]),
             ('nine levels',x0,p0)]
    results=[]
    for name,nodes,weights in samples:
        x,p=standardized(nodes,weights)
        G,D,r=gain(np.array(x,float),np.array(p,float),1.)
        target=constants(1)['Gamma']*G
        vals=[]
        for d in (mp.mpf('.01'),mp.mpf('.001'),mp.mpf('.00001')):
            cost,four,observed,residual=realization(x,p,d,g0)
            vals.append(dict(d=float(d),sigma=mp.nstr(cost,24),U=mp.nstr(four,24),
                             scaled_saving=float(observed),matrix_residual=mp.nstr(residual,6)))
        assert abs(vals[-1]['scaled_saving']-target)<2e-8
        results.append(dict(example=name,target=target,tests=vals))
    return results


def kinetic_checks():
    """Independently check the approach to the matching point with gamma=1."""
    rows=[]
    for quality in ['0.6','0.8','0.9','0.99']:
        eta=mp.mpf(quality)
        rho=mp.sqrt(1-eta**2)
        f0=2/rho
        gap=mp.mpf('1e-10')
        z=(f0-gap)/2
        mu=z*(1+rho**2*z)/(1+z)
        d2=eta**2*(1-rho**2*z*z)/(1+rho**2*z)**2
        g=(1+z)**2/(z*(1+rho**2*z))-1
        assert abs(mu-1)<gap and abs(g-1/rho)<2*gap
        assert abs(d2/gap-eta**2*rho/(1+rho)**2)<2*gap
        gain0=constants(float(1/rho))['infinity']
        exact=float(mu*(1+1/g)**2*d2*d2/gap**2)*constants(float(g))['infinity']
        target=float(eta**4*rho**2/(1+rho)**2)*gain0
        assert abs(exact-target)<1e-10
        assert (target>0)==(eta<mp.sqrt(3)/2)
        rows.append(dict(eta=float(eta),asymptote=target,leading_term_near_threshold=exact))
    return rows


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':8,
                         'axes.spines.top':False,'axes.spines.right':False,
                         'axes.linewidth':.7,'axes.labelsize':8})
    teal,navy,red='#006b60','#172b48','#a23d21'
    def save(fig,filename):
        for ext in ('pdf','png'):
            fig.savefig(ROOT/(filename+'.'+ext),dpi=255)
        plt.close(fig)
    fig,ax=plt.subplots(figsize=(3.42,2.32),layout='constrained')
    g=np.linspace(.001,2.35,601)
    den=(2/3)*(1+g**-3)
    factors=(1+1/g)**2*100/den
    top=factors*np.maximum(0,3-np.sqrt(1+4*g))**2/(24*g)
    three=factors*np.maximum(0,1-np.sqrt((1+g)/3))**2/(2*g)
    ax.fill_between(g,three,top,color='#d3ede6')
    ax.plot(g,top,color=teal,lw=1.8,label='Unrestricted')
    ax.plot(g,three,color=navy,lw=1.5,ls='--',label='6 or 7 states')
    ax.axvline(2,ymax=.73,color=red,lw=.8,ls=':')
    ax.set(xlim=(0,2.35),ylim=(0,26),xlabel='Hidden rate parameter $g$',
           ylabel='Fourth-order saving (%)',xticks=[0,.5,1,1.5,2])
    ax.legend(frameon=False,fontsize=7.2,loc='upper right')
    save(fig,'gains')
    fig,(ax,bx)=plt.subplots(2,1,figsize=(3.42,3.93),layout='constrained')
    c=constants(1)
    B=c['B']; a=c['alpha']
    u=np.linspace(-B,B,1200)
    ax.plot(u,betainc(a,a,(u/B+1)/2),color=teal,lw=1.75,label='Limiting law')
    x,p,r=grid(16,1)
    ax.step(np.r_[-B,x,B],np.r_[0,p.cumsum(),1],where='post',color=navy,lw=1,
            label='17 levels')
    ax.set(xlim=(-B,B),ylim=(-.025,1.025),ylabel='Cumulative probability',
           xlabel='Projected rate coordinate')
    ax.legend(loc='upper left',frameon=False,fontsize=7.2)
    ax.set_title('(a) Distribution at $g=1$',loc='left',fontsize=8.1,fontweight='bold')
    gaps=2**np.arange(2,11)
    for uniform,color,label,symbol in [(True,navy,'Uniform','s'),(False,teal,'Quantile','o')]:
        y=[grid(int(n),1,uniform)[-1] for n in gaps]
        bx.semilogx(gaps,y,color=color,label=label,marker=symbol,ms=3.0,linewidth=1.25)
    bx.axhline(1,color=red,ls=':',lw=1.05)
    bx.set(xlabel='Number of gaps $n$',ylabel=r'$n^2 [G_\infty-G(p)]/K_g$',
           xticks=[4,16,64,256,1024],xticklabels=['4','16','64','256','1024'])
    bx.legend(frameon=False,fontsize=7.2,loc='lower right')
    bx.set_title('(b) Loss on explicit grids',loc='left',fontsize=8.1,fontweight='bold')
    save(fig,'mesh')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--plot',action='store_true')
    args=parser.parse_args()
    out=dict(parameters=constants(1),cases=exact_cases(),kinetic=kinetic_checks(),
             scaled_grid_losses={str(n):grid(n,1)[-1] for n in [4,8,16,64,256,1024]},
             three={str(g):check_three(g) for g in [.1,.5,1,1.5,1.99]})
    assert abs(out['scaled_grid_losses']['1024']-1)<.01
    if args.plot:
        plot()
    (ROOT/'checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for row in out['cases']:
        print(row['example'],'target',row['target'],'measured',row['tests'][-1]['scaled_saving'])
    print('Scaled grid losses',out['scaled_grid_losses'])
