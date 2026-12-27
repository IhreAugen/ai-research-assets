"""Finite Fourier decisions and first-exit limits in a smooth diffusion.

Run in any empty output directory with Python, NumPy, SciPy, Matplotlib and
mpmath. No random numbers or fitted parameters are used. This script writes
decisions.pdf, decisions.csv, finite_checks.txt and first_exit.csv.
"""
from pathlib import Path
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
os.environ.setdefault("MPLCONFIGDIR", str(Path.cwd()/".plot_cache"))
from math import log, tanh, pi
from collections import defaultdict
from fractions import Fraction
import csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.stats import ncx2
from scipy.linalg import solve_banded
from scipy import __version__ as scipy_vers
import mpmath as mp

N = 32
v = 4
bg = Fraction(1,8)
sigma = 2*v*v

def shells():
    """Multiplicities include the negative frequencies."""
    weight = defaultdict(Fraction)
    for i in range(N):
        for j in range(N):
            n2 = i*i + j*j
            if n2:
                mult = (2 if i else 1)*(2 if j else 1)
                weight[n2] += mult*(1-bg)**2 * Fraction(
                    (N-i)**2*(N-j)**2, N**4)
    return dict(sorted(weight.items()))

coeff = shells()
n2 = np.array(list(coeff),dtype=float)
sq = np.array(list(coeff.values()),dtype=float)
w = sq/(2*pi*pi*n2)
speeds = np.sqrt(1+(2*pi/v)**2*n2)
W = float(w.sum())

def mean(a):
    """Backward equation solution, averaged with the stationary initial law."""
    ratio = np.exp(0.5*a*(1-speeds))*(1+np.exp(-a))/(1+np.exp(-a*speeds))
    return a*tanh(a/2)/sigma + float(w @ (1-ratio))

def ode(a, n):
    """Independent central differences on 2*n intervals for each Fourier shell."""
    h = a/(2*v*n)
    dim = 2*n-1
    ab = np.zeros((3,dim))
    ab[0,1:] = -0.5/(h*h)-v/(2*h)
    ab[2,:-1] = -0.5/(h*h)+v/(2*h)
    rhs = np.ones(dim)
    out = 0.
    for m,amp in [(0,1.)]+list(coeff.items()):
        ab[1] = 1/(h*h)+2*pi*pi*m
        val = solve_banded((1,1),ab,rhs,check_finite=False)
        out += float(amp)*val[n-1]
    return out

def enclosure(e_num,e_den,digits):
    """Interval arithmetic over the full finite sum, using exact rational inputs."""
    I=mp.iv
    I.dps=digits
    err=I.mpf(e_num)/e_den
    a=I.log((1-err)/err)
    def ch(x):
        return (I.exp(x)+I.exp(-x))/2
    out=a*(1-2*err)/sigma
    for m,amp in coeff.items():
        x=I.sqrt(1+4*I.pi**2*m/v**2)
        val=(1-ch(a/2)/ch(a*x/2))/(2*I.pi**2*m)
        out += val*amp.numerator/amp.denominator
    return out

def write_checks():
    text=[f"NumPy {np.__version__}, SciPy {scipy_vers}, mpmath {mp.__version__}, Matplotlib {matplotlib.__version__}",
          f"Fejer order = {N}, drift = {v}, uniform weight = {bg}",
          f"sigma = {sigma}, W = 2/c = {W:.15g}, distinct transverse shells = {len(w)}"]
    for digits in (35,70):
        standard = enclosure(1,5,digits)
        weak = enclosure(9,20,digits)
        strong = enclosure(1,20,digits)
        mixed = (3*weak+5*strong)/8
        assert standard > mp.iv.mpf('0.43158915')
        assert standard < mp.iv.mpf('0.43158917')
        assert mixed > mp.iv.mpf('0.40147438')
        assert mixed < mp.iv.mpf('0.40147439')
        text.extend([f"Interval endpoints at {digits} decimal digits",
                     f"M(log 4) = {standard}",f"M(log(11/9)) = {weak}",
                     f"M(log 19) = {strong}",f"mixture = {mixed}",
                     f"fractional time saved = {1-mixed/standard}"])
    text.append("Independent backward ODE check\nhalf_grid, Wald, weak, strong, mixture, maximum_absolute_error")
    exact = np.array([mean(log(4)),mean(log(11/9)),mean(log(19))])
    for n in (32,64,128,256,512,1024,2048):
        y=np.array([ode(a,n) for a in (log(4),log(11/9),log(19))])
        err=float(np.max(np.abs(y-exact)))
        text.append(', '.join([str(n)]+[f'{x:.12g}' for x in (*y,(3*y[1]+5*y[2])/8,err)]))
    assert err<2.e-7
    text.append("All checks passed. Finite model only. No path simulations.")
    Path('finite_checks.txt').write_text('\n'.join(text)+'\n',encoding='utf-8')
    print('\n'.join(text[-9:]))

def record(path, header, cols):
    with open(path,'w',newline='',encoding='utf-8') as file:
        out = csv.writer(file,lineterminator='\n')
        out.writerow(header)
        out.writerows(zip(*cols))

def plot():
    e=np.linspace(.01,.5,491)
    m=np.array([mean(log((1-z)/z)) for z in e])
    ml=mean(log(19))
    mh=mean(log(11/9))
    chord=(.45-e)/.40*ml+(e-.05)/.40*mh
    chord[(e<.05-1e-12)|(e>.45+1e-12)]=np.nan
    record("decisions.csv",["per_hypothesis_error","fixed_threshold_time","two_threshold_time"],
           [e,m,[x if np.isfinite(x) else '' for x in chord]])
    t=np.linspace(0,18,361)
    lambdas=[0,2,6]
    curves=[ncx2.sf(t,2,l) for l in lambdas]
    record("first_exit.csv",["scaled_time"]+['survival_nc_'+str(l) for l in lambdas],
           [t]+curves)
    plt.rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'dejavusans',
        'pdf.fonttype':42,'ps.fonttype':42,'font.size':8.7,'axes.titlesize':9,
        'axes.labelsize':9,'axes.spines.top':False,'axes.spines.right':False,
        'axes.linewidth':.7,'xtick.major.width':.65,'ytick.major.width':.65,
        'xtick.major.size':3,'ytick.major.size':3,'axes.axisbelow':True})
    blue='#125b87'; orange='#ba4b12'; green='#237768'; ink='#182735'
    fig,ax=plt.subplots(1,2,figsize=(7.0,2.8))
    for p, title in zip(ax,['(a)  A smooth torus model','(b)  Limiting decision times']):
        p.grid(axis='y',color='#dde3e7',lw=.55)
        p.set_title(title,loc="left",fontweight='bold',color=ink,pad=7)
        p.spines['bottom'].set_color(ink);p.spines['left'].set_color(ink)
    p=ax[0]
    p.plot(e,m,color=blue,lw=1.85,label='Fixed threshold')
    p.plot(e,chord,color=orange,lw=1.65,ls='--',label='Two thresholds')
    p.plot([.05,.45],[ml,mh],linestyle='None',marker='o',mec=orange,mfc='white',ms=4)
    y1=mean(log(4));y2=(5*ml+3*mh)/8
    p.plot([.2,.2],[0,y1],color='#89949e',ls=':',lw=.75)
    p.scatter([.2,.2],[y1,y2],s=17,color=[blue,orange],zorder=5,edgecolor='white',lw=.45)
    p.annotate('6.98% less time',xy=(.2,y2),xytext=(.035,.26),
               arrowprops=dict(arrowstyle='->',lw=.75,color=ink),fontsize=8,color=ink,bbox=dict(facecolor='white',edgecolor='none',pad=.1))
    p.set(xlabel=r'Error under each hypothesis $\varepsilon$',ylabel='Mean decision time',
          xlim=(0,.5),ylim=(0,.75),xticks=np.arange(0,.51,.1),yticks=np.arange(0,.71,.15))
    p.legend(loc='upper right',fontsize=7.5,frameon=False,handlelength=2.2,
             handletextpad=.6,borderaxespad=0.)
    p=ax[1]
    for l,y,color,ls in zip(lambdas,curves,[blue,green,orange],['-','--','-.']):
        label=(r'$b/\sigma={}$'.format(l) if l else 'Fixed threshold')
        p.plot(t,y,color=color,ls=ls,lw=1.8,label=label)
    p.set(xlabel=r'Scaled time $t$',ylabel=r'Survival probability $\Pr(c\tau_a>t)$',
          xlim=(0,18),ylim=(0,1.04),xticks=np.arange(0,19,3),yticks=np.arange(0,1.1,.2))
    p.legend(loc='upper right',fontsize=7.7,frameon=False,handlelength=2.5,
             handletextpad=.55,borderaxespad=0.)
    fig.subplots_adjust(left=.082,right=.98,top=.88,bottom=.18,wspace=.30)
    fig.savefig('decisions.pdf',metadata={'CreationDate':None,'ModDate':None,
                'Title':'Physical decision times and first-exit limits','Creator':'decision_checks.py'})
    plt.close(fig)

if __name__=='__main__':
    write_checks()
    plot()
