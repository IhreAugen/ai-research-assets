"""Blind clock experiments on a binomial count chain. CPU-only, no random inputs.
Rebuilds all CSV tables and figures used in the manuscript.
Use --quick for a reduced check without writing the paper figures.
"""
import os
for _key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[_key]='4'
from math import log,exp
from pathlib import Path
import csv
import argparse
import numpy as np
from scipy.special import logsumexp, expit
from verify import wf_kernel, wf_invariant, epr
from green import g_coeff, poisson_kernel
HERE=Path(__file__).resolve().parent

def write_table(name,header,rows):
    with (HERE/(name+'.csv')).open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f)
        w.writerow(header.split())
        w.writerows(rows)

def observations(n,theta,alpha=0.,rule='linear'):
    p,l=wf_kernel(n,theta,alpha,rule)
    pi=wf_invariant(p)
    a=(pi[0]+pi[-1])*theta
    v=p@p
    with np.errstate(divide='ignore'):
        lv=np.log(v)
    # Keep the union of the significant tails. Handle a vanishing reverse
    # entry by recomputing the two-step probability with logsumexp.
    f=pi[:,None]/a
    threshold=1.e-38
    keep=(p*f>threshold)|(v*f>threshold)
    ii,jj=np.where(np.triu(keep|keep.T,1))
    def entries(i,j):
        h=lv[i,j]
        gone=np.where(~np.isfinite(h))[0]
        if len(gone):
            h[gone]=logsumexp(l[i[gone],:]+l[:,j[gone]].T,axis=1)
        return np.log(pi[i]/a)+l[i,j],np.log(pi[i]/a)+h
    l0,u0=entries(ii,jj)
    l1,u1=entries(jj,ii)
    endpoints=(ii==0)|(jj==n)
    def compute(e):
        assert 0.<e<1.
        le,lm=log(e),np.log1p(-e)
        lx=np.logaddexp(l0+lm,u0+le)
        ly=np.logaddexp(l1+lm,u1+le)
        x,y=np.exp(lx),np.exp(ly)
        bx=np.exp(u0+le-lx)
        by=np.exp(u1+le-ly)
        val=(x-y)*(lx-ly)
        der=(((e-bx)*x-(e-by)*y)*(lx-ly)+(x-y)*(by-bx))/(1.-e)
        return tuple(map(float,(val.sum(),der.sum(),der[endpoints].sum(),der[~endpoints].sum())))
    return compute

def rho_vec(n=128):
    g=g_coeff(n)
    return g[1:]*np.exp(-np.arange(1,n+1))
rho=rho_vec()
kappa=np.arange(len(rho))@rho

def profile(theta,gamma):
    t=-log(theta)
    r=np.arange(1,len(rho))
    limit=rho[1:]@np.minimum(r,gamma)
    deriv=rho[1:]@expit(t*(r-gamma)-1.)
    return limit,deriv

def check():
    print('kappa, sum rho',kappa,rho.sum())
    for n,theta in [(64,1.e-4),(256,1.e-8),(512,1.e-15)]:
        f=observations(n,theta)
        for gamma in (.5,1.,1.5,2.,2.5,3.,3.5):
            e=theta**gamma
            s,d,de,di=f(e)
            limit,b=profile(theta,gamma)
            print(n,theta,gamma,*('%.9g'%z for z in (s/-log(theta),limit,d,b,di)))
            h=.0001
            diff=(f(e*exp(-h))[0]-f(e*exp(h))[0])/(2*h)
            assert abs(diff-d)<1.e-7,(diff,d)
    for a in (-2.,4.):
        for rule in ('linear','fitness'):
            n,theta=96,1.e-5
            p,l=wf_kernel(n,theta,a,rule)
            pi=wf_invariant(p)
            c=theta*(pi[0]+pi[-1])
            f=observations(n,theta,a,rule)
            for e in (.01,.1,.9):
                raw=epr(pi,(1-e)*p+e*(p@p))/c
                assert abs(raw-f(e)[0])<2.e-11,(raw,f(e)[0])
    print('Derivative finite-difference tests and direct mixture tests passed.')

def laplace_finite(n,theta,sgrid,u=1.,m=1):
    """Finite chain exact matrix product, no rare-event sampling."""
    p,l=wf_kernel(n,theta)
    pi=wf_invariant(p)
    if m!=1:
        p=np.linalg.matrix_power(p,m)
        with np.errstate(divide='ignore'):
            l=np.log(p)
        for i,j in zip(*np.where(~np.isfinite(l))):
            assert p[j,i]<1.e-22
    steps=int(np.floor(u/theta+.000001))
    out=[]
    for s in sgrid:
        if s==0. or s==1.:
            out.append(1.)
            continue
        a=np.exp((1-s)*l+s*l.T)
        a[np.diag_indices_from(a)]=p.diagonal()
        v=pi**(1-s)@np.linalg.matrix_power(a,steps)@pi**s
        out.append(v)
    return np.array(out)

def laplace_limit(n,sgrid,u=1.,m=1):
    """Short-return resolvent with exact observed kernel formulas for m=1,2.
    Omit excursions reaching an observed state >n. Calls use 0<=s<=1.
    At s=0,1 return the one-sided thermodynamic limit, including the missing mass.
    """
    from scipy.special import gammaln
    ix=np.arange(1,n+1,dtype=float)
    lb=gammaln(ix+1)
    logP=ix[None,:]*np.log(ix[:,None])-ix[:,None]-lb[None,:]
    if m==1:
        h=1.
        logend=-ix
        logeta=np.full(n,-np.inf)
        logeta[0]=0.
    elif m==2:
        h=2.-exp(-1.)
        logend=ix*(exp(-1.)-1)
        logeta=-1.-lb-log(h)
        logeta[0]=np.log1p(np.exp(-1.))-log(h)
        # K^2(i,j)=exp[i(e^-1-1)] T_j(i/e)/j!, where T_j are Touchard polynomials.
        # The recurrence is evaluated at n arguments with a logarithmic scale.
        lp=np.log(ix)-1.
        table=np.arange(n+1)*0.
        table[:]=-np.inf
        table[0]=0.
        for j in range(1,n+1):
            k=ix[:j]
            table[1:j+1]=np.logaddexp(table[1:j+1]+np.log(k),table[:j])
            table[0]=-np.inf
            logP[:,j-1]=logend-lb[j-1]+logsumexp(lp[:,None]*k[None,:]+table[None,1:j+1],axis=1)
    else:raise ValueError('m must be 1 or 2')
    out=[]
    for s in sgrid:
        if s==0. or s==1.:
            out.append(exp(u*(rho[0]-1.)) if m==1 else 1.)
            continue
        T=np.exp((1-s)*logP+s*logP.T)
        x=np.exp((1-s)*logeta+s*logend)
        y=np.exp((1-s)*logend+s*logeta)
        val=x@np.linalg.solve(np.eye(n)-T,y)
        out.append(exp(u*h*(val-1.)))
    return np.array(out)

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
plt.rcParams.update({
    'font.family':'DejaVu Sans','mathtext.fontset':'stix','font.size':9.5,
    'axes.spines.top':False,'axes.spines.right':False,'axes.linewidth':.8,
    'xtick.direction':'out','ytick.direction':'out','legend.frameon':False,
    'axes.labelsize':10.5, 'axes.labelcolor':'#192e40','axes.edgecolor':'#405566',
    'xtick.color':'#334856','ytick.color':'#334856','text.color':'#192e40',
    'axes.titleweight':'bold','axes.titlesize':9.7,
    'pdf.fonttype':42,'ps.fonttype':42,'savefig.dpi':200,
    'lines.linewidth':1.6
})
navy,teal,orange,ice,grey='#17344b','#007C79','#B7441A','#DEF1ED','#748590'
def panels(titles,size=(7.05,2.8)):
    fig,ax=plt.subplots(1,len(titles),figsize=size,constrained_layout=True)
    for i,(a,title) in enumerate(zip(ax,titles)):
        a.set_title('('+chr(97+i)+')  '+title,loc='left',pad=6.5)
        a.tick_params(length=3,pad=3,labelsize=8.6)
        a.grid(axis='y',color='#d5dfe1',lw=.55,zorder=-5)
        a.set_axisbelow(True)
    return fig,ax
def save(fig,name):
    for ext in ('pdf','png'):fig.savefig(HERE/(name+'.'+ext),bbox_inches='tight',pad_inches=.04,facecolor='white')
    plt.close(fig)
def response_figure():
    fig,(a,b)=panels(('Information per record','Response to clock errors'),(7.15,2.85))
    grid=np.linspace(.14,3.72,129)
    dense=np.linspace(.03,3.8,400)
    ref=np.array([profile(.001,g)[0] for g in dense])
    a.plot(dense,ref,color=navy,zorder=2,lw=1.65,label=r'$\sum_i \rho_i \min\{i-1,\gamma\}$')
    a.axhline(kappa,color=grey,ls=':',lw=1.05)
    a.text(.12,kappa+.004,r'tagged limit $\kappa$',fontsize=8,color=grey)
    rows=[]
    for n,t,col,mark in [(128,1.e-4,orange,'s'),(256,1.e-12,teal,'o')]:
        f=observations(n,t)
        vals=np.array([f(t**g) for g in grid])
        v=vals[:,0]/(-log(t))
        resp=vals[:,1]
        theory=[profile(t,g)[1] for g in dense]
        lab=r'$N=%d,\ \theta=10^{-%d}$'%(n,-np.log10(t))
        a.plot(grid,v,color=col,ls='none',marker=mark,markevery=6,mfc='white',markersize=3.5,mew=1.,label=lab,zorder=3)
        b.plot(dense,theory,color=col,lw=1.4)
        b.plot(grid,resp,color=col,ls='none',marker=mark,markevery=4,mfc='white',markersize=3.4,mew=.9)
        for g,x,y in zip(grid,v,vals):
            rows.append([n,t,g,x,*y[1:],*profile(t,g)])
    for ax in (a,b):
        ax.set(xlabel=r'$\gamma=\log(1/\varepsilon)\,/\,\log(1/\theta)$',xlim=(0,3.8),xticks=[0,1,2,3])
    a.set(ylabel=r'$\sigma/(a_N\log(1/\theta))$',ylim=(0,.275))
    a.legend(loc='lower right',fontsize=8.2,handlelength=1.6)
    b.set(yscale='log',ylim=(.002,.26),ylabel=r'$-\varepsilon\,\partial_\varepsilon\sigma/a_N$')
    b.set_yticks([.003,.01,.03,.1,.2],['.003','.01','.03','.10','.20'])
    b.minorticks_off()
    for j in (1,2,3):
        b.axvline(j,ls=':',color=grey,zorder=0,lw=.75)
    save(fig,'clock_steps')
    write_table('clock_profile','N theta gamma S_scaled derivative endpoint interior F derivative_theory',rows)

def mgf_figure(ncut=384):
    # Scalar exponential moments in the window n=floor(u/theta), u=1.
    fig,axes=panels(('Every step','Every other step'),(7.12,2.8))
    grid=np.r_[0.,.005,.0125,np.linspace(.025,.5,20)]
    full=np.r_[grid,1-grid[-2::-1]]
    rows=[]
    for ax,m in zip(axes,[1,2]):
        low=laplace_limit(ncut,grid,m=m)
        high=np.minimum(1.,low+m/(ncut+1))
        high[0]=low[0]
        mir=lambda a:np.r_[a,a[-2::-1]]
        ax.fill_between(full,mir(low),mir(high),color=teal,alpha=.24,zorder=1)
        ax.plot(full,(mir(low)+mir(high))*.5,color=teal,lw=1.3,label='excursion limit')
        for t,col,marker in [(1.e-3,orange,'s'),(1.e-7,navy,'o')]:
            y=laplace_finite(128,t,full,m=m)
            assert np.max(np.abs(y-y[::-1]))<5.e-8
            assert max(y)<1+1.e-7
            ax.plot(full,y,color=col,lw=.9,marker=marker,mfc='white',markersize=3.2,markevery=2,mew=.8,label=r'$\theta=10^{-%d}$'%(-np.log10(t)))
            rows.extend([[m,128,t,s,z,a,b] for s,z,a,b in zip(full,y,mir(low),mir(high))])
        ax.set(xlabel=r'tilt $s$',ylabel=r'$\langle e^{-s Z_N}\rangle$',xlim=(-.02,1.02),ylim=(.815,1.009) if m==1 else (.92,1.005))
        ax.set_xticks([0,.25,.5,.75,1],['0','.25','.5','.75','1'])
        if m==1:
            ax.plot([0,1],[low[0],low[0]],marker='o',color=teal,markerfacecolor='white',ls='none',ms=4)
            ax.legend(loc='upper center',fontsize=8.,handlelength=1.7)
        else:
            ax.text(.5,.986,r'$N=128,\quad u=1$',ha='center',fontsize=9.)
    save(fig,'clock_movies')
    write_table('clock_movies','m N theta s moment limiting_low limiting_high',rows)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--quick',action='store_true')
    args=parser.parse_args()
    check()
    if not args.quick:
        response_figure()
        mgf_figure(512)
        print('Tables and plots written.')
