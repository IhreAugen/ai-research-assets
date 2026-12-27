"""Independent laboratory-time Laplace check on S^1 x S^2, unit sphere.
Use python sphere_check.py. Physical scale in time units of the generators.
No Monte Carlo simulation, fitting, or GPUs.
"""
import os
for var in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[var]="1"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
os.environ.setdefault("MPLCONFIGDIR",os.path.join(os.getcwd(),".plot_cache"))
import csv
from math import pi,log,sqrt,tanh,exp
from pathlib import Path
import numpy as np
from scipy.linalg import solve_banded
from scipy.special import digamma
from scipy import __version__ as scipy_vers

v = 1/8
sigma = 2*v*v

def clock(power):
    k = float(2**power)
    delta = 1/k
    hk = digamma(k+1)+np.euler_gamma
    h2 = digamma(2*k)+np.euler_gamma
    c = (1+delta)**2/(2*hk-h2-1)
    phi_max = (1+delta)*(hk-1)/(2*hk-h2-1)
    return k,delta,c,phi_max

def profile(power,step,padding=28):
    k,d,c,ph=clock(power)
    width=log(k)+2*padding
    n=int(np.ceil(width/step))
    h=width/n
    t=-log(k)-padding+h*(np.arange(n)+.5)
    x=np.exp(t)/(1+np.exp(t))
    p=np.exp(t)/(1+np.exp(t))**2
    r=(k*x*np.exp(-k*np.log1p(np.exp(t)))+d*p)/(1+d)
    assert abs(h*r.sum()-1)<1e-9 and abs(h*p.sum()-1)<1e-9
    return h,p/p.sum(),r/r.sum(),c,ph

def exit_rates(a,N,J):
    length=a/(2*v)
    rates=.5*(v*v+(pi*(np.arange(N)+.5)/length)**2)
    means=1/rates
    tail=a*tanh(a/2)/sigma-means.sum()
    assert tail>0
    upper_var=(2*length**2/pi**2)**2/(3*(N-.5)**3)
    err=(upper_var+tail**2/J)/(means.sum()**2-(means**2).sum())
    return np.r_[rates,np.full(J,J/tail)],err

def discrete(profile,a,s,N=384,J=192):
    h,p,r,c,_=profile
    rates,err=exit_rates(a,N,J)
    n=len(p)
    sol=np.ones(n)
    diag=np.full(n,1/h)
    diag[0]=diag[-1]=.5/h
    diag+=s*c*r
    for rate in rates:
        ab=np.full((3,n),-.5/h)
        ab[1]=diag+rate*p
        inp=rate*p*sol
        sol=solve_banded((1,1),ab,inp,overwrite_ab=True,overwrite_b=True,check_finite=False)
    return float(r@sol),err

def plot(rows):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'dejavusans',
        'pdf.fonttype':42,'ps.fonttype':42,'font.size':8.4,'axes.titlesize':9.1,
        'axes.labelsize':9,'axes.spines.top':False,'axes.spines.right':False,
        'axes.linewidth':.7,'xtick.major.width':.65,'ytick.major.width':.65,
        'xtick.major.size':3,'ytick.major.size':3,'axes.axisbelow':True})
    blue='#125b87'; orange='#ba4b12'; green='#237768'; ink='#182735'
    fig,ax=plt.subplots(1,2,figsize=(7.0,2.9))
    data=np.array(rows)
    for panel,lam,title in zip(ax,[.1,.5],['(a)   '+r'$\lambda=0.1$','(b)   '+r'$\lambda=0.5$']):
        panel.grid(axis='y',color='#dde3e7',lw=.45)
        panel.set_title(title,loc="left",fontweight='bold',color=ink,pad=6)
        for beta,color,marker,label in zip([0.,2.,6.],[blue,green,orange],['o','s','^'],
                          [r'Fixed $a=1$',r'$c\,a/\sigma=2$',r'$c\,a/\sigma=6$']):
            select=data[(data[:,3]==beta)&(data[:,5]==lam)]
            x=np.log2(select[:,0])
            panel.plot([x[0],x[-1]],[select[0,6]]*2,color=color,ls=(0,(3,2)),lw=1.15)
            panel.plot(x,select[:,9],marker=marker,mew=.8,markerfacecolor='white',
                       lw=1.55,ms=4.1,color=color,label=label)
        panel.set(xlim=(3.8,9.2),xticks=np.arange(4,10),xticklabels=[16,32,64,128,256,512],
                  xlabel=r'Concentration power $m=\log_2 k$')
        panel.tick_params(axis='both',labelsize=8.2)
    ax[0].set(ylim=(.45,.88),yticks=np.arange(.5,.9,.1),
              ylabel=r'$\mathbb{E}\,\exp(-\lambda c\tau_a)$')
    ax[1].set(ylim=(.07,.55),yticks=np.arange(.1,.6,.1))
    lines,labels=ax[0].get_legend_handles_labels()
    lines.append(plt.Line2D([],[],color='#384754',ls=(0,(3,2)),lw=1.2))
    labels.append("Limiting value")
    fig.legend(lines,labels,ncol=4,frameon=False,fontsize=8.3,loc='lower center',
               columnspacing=1.6,handletextpad=.6,borderaxespad=.4)
    fig.subplots_adjust(left=.085,right=.98,top=.875,bottom=.27,wspace=.23)
    fig.savefig('sphere_check.pdf',metadata={'CreationDate':None,'ModDate':None,
             'Title':'Laplace transforms of decision times on a sphere','Creator':'sphere_check.py'})
    plt.close(fig)

def run():
    rows=[]
    for power in (16,32,64,128,256,512):
        k,delta,c,phi=clock(power)
        grids=[profile(power,h) for h in (.25,.125,.0625)]
        for b_s in (0.,2.,6.):
            a=1. if b_s==0 else sigma*b_s/c
            for lam in (.1,.5):
                targets=[discrete(g,a,lam) for g in grids]
                ys=[p[0] for p in targets]
                tail=targets[-1][1]
                limit=exp(-b_s*lam/(1+2*lam))/(1+2*lam)
                rows.append([power,c,phi,b_s,a,lam,limit,*ys,
                             abs(ys[1]-ys[2]),tail,abs(ys[-1]-limit)])
        print("k=2^%d, c=%.8g, absolute errors = "%(power,c),
              " ".join("%.5g"%e[-1] for e in rows[-6:]), flush=True)
    with open("sphere_check.csv","w",encoding="utf-8",newline="") as fp:
        out=csv.writer(fp,lineterminator="\n")
        out.writerow(["power","c","max_phi","target_ca_over_sigma","threshold","lambda","limiting_transform",
                 "mesh_0.25","mesh_0.125","mesh_0.0625","last_mesh_difference","exit_transform_error_bound",
                 "absolute_limit_difference"])
        out.writerows(rows)
    max_mesh=max(x[-3] for x in rows)
    max_tail=max(x[-2] for x in rows)
    lines=[f"NumPy {np.__version__}, SciPy {scipy_vers}",
           "S1 x S2. Constant longitudinal drift v=1/8. Transverse law (k(1-x)^(k-1)+1/k)/(1+1/k).",
           "The fixed threshold a=1 is coded target_ca_over_sigma = 0.",
           "Midpoint masses, logit coordinate, interval padding 28, 384 distinct resolvents and Erlang tail shape 192.",
           f"Maximum absolute last mesh difference = {max_mesh:.8g}",
           f"Maximum exit transform approximation bound on a discrete operator = {max_tail:.8g}",
           "The mesh difference is a numerical check and is not a rigorous error bound for the continuum.",
           "Each entry is a deterministic computation of a Laplace transform, not a trajectory estimate."]
    assert max_mesh<8e-6 and max_tail<2.1e-6
    for j in range(6):
        vals=[e[-1] for e in rows[j::6]]
        assert all(x>y for x,y in zip(vals,vals[1:]))
    plot(rows)
    print("\n".join(lines))
    Path("sphere_notes.txt").write_text("\n".join(lines)+"\n",encoding="utf-8")

if __name__=="__main__":
    run()
