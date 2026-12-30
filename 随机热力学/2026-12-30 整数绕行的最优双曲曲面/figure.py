"""Figures for the extremal winding problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import math
import numpy as np
from fractions import Fraction as Q
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import patches
from matplotlib.ticker import FixedLocator,FuncFormatter,NullLocator
from matplotlib.lines import Line2D

ROOT=Path(__file__).resolve().parent
ink='#163b59'
sea='#006864'
rust='#aa430f'
muted='#49677a'
light='#d7e4e9'
plum='#65459a'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.5,'axes.labelsize':9,
    'axes.titleweight':'bold','axes.titlesize':9.5,'axes.edgecolor':muted,
    'axes.spines.top':False,'axes.spines.right':False,'axes.labelcolor':ink,
    'axes.linewidth':.7,'xtick.labelsize':8,'ytick.labelsize':8,
    'xtick.color':ink,'ytick.color':ink,'legend.fontsize':8,'legend.frameon':False,
    'text.color':ink,'lines.linewidth':1.6,'pdf.fonttype':42,'figure.dpi':115,
    'savefig.dpi':275,'axes.axisbelow':True})
def read(name):
    with (ROOT/(name+'.csv')).open(encoding='utf8') as f:
        return list(csv.DictReader(f))
def save(fig,name,title):
    fig.savefig(ROOT/(name+'.pdf'),metadata={'Title':title,'Creator':'figure.py',
                'CreationDate':None,'ModDate':None})
    fig.savefig(ROOT/(name+'.png'),metadata={'Software':'figure.py'})
    plt.close(fig)


def paper(w=6.72,h=2.38,n=2):
    fig,axs=plt.subplots(1,n,figsize=(w,h),squeeze=False)
    fig.subplots_adjust(left=.09,right=.978,top=.83,bottom=.215,wspace=.35)
    for ax in axs.ravel():
        ax.grid(axis="y",color=light,lw=.65)
        ax.tick_params(which='major',length=3,pad=3)
    return fig,axs[0]

def head(ax,label,title):
    ax.set_title(f'({label})  {title}',loc='left',pad=7.5,color=ink)

def boundary():
    fig,(a,b)=paper(h=2.47)
    rows=[r for r in read("uniform") if Q(r["s"])<=2]
    x=np.array([float(Q(r['s'])) for r in rows])
    for col,color,ls,name in [('free_lo',sea,'-',r'Free profile  $B(s)$'),('fixed_lo',rust,'--','Uniform profile')]:
        y=[float(r[col]) for r in rows]
        a.plot(x,y,ls=ls,color=color,label=name)
    a.set(ylim=(.24,1.03),xlim=(0,2.01),xlabel=r'Speed $s$',ylabel='Cost / Gaussian cost',
          yticks=[.3,.5,.7,.9],xticks=[0,.5,1,1.5,2])
    a.legend(loc="upper right",handlelength=1.6,borderpad=.1)
    head(a,'a','Limit at vanishing energy')
    rows=[r for r in read("profiles") if r["s"]=='1/2']
    x=np.array([int(r["i_over_160"])/160 for r in rows])
    y=np.array([float(r["current_lo"]) for r in rows])
    b.plot(x,y,color=sea,label='Free')
    b.axhline(1,color=rust,ls='--',label='Uniform',lw=1.6)
    b.fill_between(x,1,y,where=y>=1,color='#bfe0d5',alpha=.8,interpolate=True)
    b.fill_between(x,1,y,where=y<1,color='#f7dfc8',alpha=.84,interpolate=True)
    head(b,'b',r'Where the current goes, $s=1/2$')
    b.set(xlabel=r'Conformal distance $u$',ylabel='Current / mean',xlim=(0,1),
          xticks=[0,.25,.5,.75,1],ylim=(.43,1.38),yticks=[.5,.75,1,1.25])
    b.text(.5,.75,'Same total winding',ha='center',fontsize=8,color=muted)
    save(fig,"limit","Vanishing-energy limit and redistribution of the transverse current")

def closing():
    fig,(a,b)=paper(h=2.43)
    data=read('moments')
    for s,color,mark in [('2',sea,'o'),('1/2',plum,'s'),('1/8',rust,'^')]:
        rows=[r for r in data if r['s']==s]
        x=np.array([int(r['j']) for r in rows])
        a.plot(x,[float(r['scaled_mass']) for r in rows],color=color,lw=1.35,
            label=r'$s='+s+'$',marker=mark,ms=3,markevery=2)
    a.axhline(1,color=muted,ls='--',lw=.9)
    a.set(xlabel=r'Pinching depth $j=-\log_2\ell$',ylabel='Mass gain / leading term',
        xlim=(0,115),ylim=(.22,1.07),xticks=[0,25,50,75,100],yticks=[.25,.5,.75,1])
    a.legend(loc='lower right',ncol=1,labelspacing=.21,borderpad=.1)
    head(a,'a','Logarithmic mass correction')
    rows=read('rounding')
    x=np.array([float(Q(r['delta'])) for r in rows])
    y=np.array([float(Q(r['minimum_y'])) for r in rows])
    b.fill_between(x,0,y,color='#d8ede5')
    b.plot(x,y,color=sea)
    b.text(.5,.84,'Escape excluded',color=sea,ha='center',fontsize=8.6,weight='bold')
    b.text(.5,.52,'by this pair',color=sea,ha='center',fontsize=8.6)
    b.text(.035,1.93,'Undecided',color=muted,fontsize=7.3)
    b.set(xlabel=r'Period difference $\delta$',ylabel=r'$K s\,\sigma_g(s)/(1+\kappa)$',xlim=(0,1),
          xticks=[0,.25,.5,.75,1],ylim=(0,2.25),yticks=[0,.5,1,1.5,2])
    head(b,'b','Two adjacent integer choices')
    save(fig,'closing','Opening a thin neck and the adjacent integer obstruction')

def slopes():
    fig,(a,b)=paper(h=2.52)
    data=read('slopes')
    for k,color in [('1/100',rust),('1/2',plum),('1',sea)]:
        rows=[r for r in data if r['tau_over_threshold']=='0' and r['kappa']==k]
        j=np.array([int(r['j']) for r in rows])
        y=np.array([float(r['excess_lo']) for r in rows])
        a.plot(j,y,color=color,label=r'$a='+k+'$',lw=1.5)
        a.scatter(j[y<0],y[y<0],color=color,s=11,zorder=4)
    a.set_yscale('symlog',linthresh=1.e-7,linscale=.58)
    a.axhline(0,color=muted,lw=.9)
    a.set(xlabel=r'$j$ at $z=2^{-j}$',ylabel=r'$D_{a,0}(z)-a/z$',xlim=(.5,33),
      xticks=[1,8,16,24,32],yticks=[-.001,0,1e-5,.001,.1])
    a.set_yticklabels([r'$-10^{-3}$','0',r'$10^{-5}$',r'$10^{-3}$',r'$10^{-1}$'])
    a.legend(loc='lower right',fontsize=7.2,labelspacing=.1,borderpad=.05,handlelength=1.3)
    head(a,'a','Sign at a finite cutoff')
    data=read('turning')
    x=np.array([float(Q(r['kappa'])) for r in data])
    y=np.array([float(r['z_lo']) for r in data])
    b.plot(x,y,'--',color=muted,lw=1)
    b.scatter(x,y,color=sea,s=22)
    b.set_xscale("log")
    b.set(xlabel=r'Cusp exponent $a$',ylabel=r'Sign change $z_*$',xlim=(.007,3.5),ylim=(0,1.51),
          xticks=[.01,.05,.25,1,2.5],yticks=[0,.5,1,1.5])
    b.set_xticklabels(['0.01','0.05','0.25','1','2.5'])
    b.xaxis.set_minor_locator(NullLocator())
    b.text(.012,1.1,'Negative above',color=rust,fontsize=8)
    b.text(.34,.21,'Positive below',color=sea,fontsize=8)
    head(b,'b','Unique transition point')
    fig.subplots_adjust(left=.11,wspace=.39)
    save(fig,'slopes','Half-neck cutoff test at zero angular tilt')
if __name__=='__main__':
    boundary()
    closing()
    slopes()
