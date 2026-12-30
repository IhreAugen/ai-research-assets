"""Figures for the response problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
import numpy as np
from flint import arb
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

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
def meta(name):
    return json.loads((ROOT/(name+'.json')).read_text(encoding='utf8'))
def save(fig,name,title):
    fig.savefig(ROOT/(name+'.pdf'),metadata={'Title':title,'Creator':'figure.py',
                'CreationDate':None,'ModDate':None})
    fig.savefig(ROOT/(name+'.png'),metadata={'Software':'figure.py'})
    plt.close(fig)


def col(data,key):
    return np.array([float(r[key]) for r in data])

def strip(ax):
    ax.grid(axis='y',lw=.55,color=light)
    ax.tick_params(length=3)

def readings():
    data=read('curves')
    fig,ax=plt.subplots(figsize=(3.48,2.42),layout='constrained')
    for name,color,ls,label in [('broad',sea,'-',r'$0.5,\ 3.5,\ 100$'),
                               ('original',ink,'--',r'$0.5,\ 1,\ 2$'),
                               ('lossless',rust,'-.',r'$3,\ 6,\ 12$')]:
        q=[r for r in data if r['design']==name]
        t=col(q,'epsilon')*100
        ax.plot(t,col(q,'limit'),color=color,ls=ls,label=label)
        if name=='original':
            old=col(q,'old_bound')
    ax.plot(t,old,':',color=plum,lw=1.7,label='Old bound, set 2')
    ax.set(xlim=(0,1.5),ylim=(-.045,2.06),xticks=[0,.3,.6,.9,1.2,1.5],
           xlabel=r'Allowed relative error  $\varepsilon$  (%)',
           ylabel='Weak-signal minimum')
    ax.legend(loc='lower right',bbox_to_anchor=(1.008,.663),fontsize=7.5,
              labelspacing=.35,handlelength=2.4,handletextpad=.55)
    strip(ax)
    save(fig,'readings','Lowest compatible dissipation for three finite designs')

def frontier():
    data=read('placement')
    t=col(data,'epsilon')*100
    fig,(ax,bx)=plt.subplots(1,2,figsize=(6.96,2.4),layout='constrained')
    for name,color,ls,label in [('optimum',ink,'-','Supremum'),
                               ('rate100',sea,'--',r'$d=100$'),
                               ('rate10',rust,'-.',r'$d=10$')]:
        ax.plot(t,col(data,name),color=color,ls=ls,label=label)
    for name,color,ls,label in [('w',ink,'-',r'Middle rate $w$'),('a',sea,'--',r'First rate $a$')]:
        bx.plot(t,col(data,name),color=color,ls=ls,label=label)
    e=100*float(arb(meta('transition')['epsilon']))
    for p in (ax,bx):
        strip(p)
        p.set(xlim=(0,9.4),xlabel=r'Allowed relative error  $\varepsilon$  (%)')
        p.legend(loc='upper right',labelspacing=.32)
        p.axvline(e,ls=':',color=plum,lw=1.1)
    ax.set(ylim=(-.03,2.06),ylabel='Weak-signal minimum')
    bx.set(ylim=(-.09,7.8),ylabel='Laplace rate')
    bx.text(e+.19,6.48,r'$\varepsilon_\dagger$',color=plum,fontsize=10)
    ax.set_title('(a)  Cost of a finite last rate',loc='left',color=ink,pad=6)
    bx.set_title('(b)  Two rates that stay finite',loc='left',color=ink,pad=6)
    save(fig,'frontier','Design supremum and finite last rates')

def low():
    data=read('witness')
    fig,ax=plt.subplots(figsize=(3.48,2.48),layout='constrained')
    ax.axhspan(-1,1,color='#e7f4f0')
    for t in (-1,1):
        ax.axhline(t,color=muted,lw=.8,ls=':')
    for i,color,ls,label in [(10000,rust,'-',r'$1\%$'),(20000,ink,'--',r'$2\%$')]:
        z=[r for r in data if int(r['ppm'])==i]
        ax.semilogx(col(z,'rate'),col(z,'ratio'),color=color,ls=ls,label=label)
    w=next(r for r in read('fourth') if int(r['ppm'])==10000)
    x,y=float(arb(w['probe'])),100*float(arb(w['relative_error']))
    ax.scatter([x],[y],color=rust,s=13,zorder=6)
    ax.annotate('Extra reading',xy=(x,y),xytext=(.42,-1.97),fontsize=7.9,
                color=rust,arrowprops=dict(arrowstyle='-',color=rust,lw=.7))
    ax.set(xlim=(.004,900),ylim=(-3.18,1.21),yticks=[-3,-2,-1,0,1],
           xlabel=r'Laplace rate $s$',ylabel=r'Relative error divided by $\varepsilon$')
    ax.legend(ncol=2,loc='lower right',columnspacing=1.2,handletextpad=.45)
    save(fig,'fourth_test','Testing two limiting models outside their three design rates')

def tuning():
    data=read('amplitudes')
    fig,(ax,bx)=plt.subplots(1,2,figsize=(6.96,2.4),layout='constrained')
    z=[r for r in data if r['design']=='adjusted']
    t=col(z,'r')
    ax.plot(t,col(z,'a')/3,color=sea,label='Stationary design')
    ax.plot(t,1+t*239/312,ls='--',color=ink,label='First order')
    ax.set(ylabel='Common rate factor',ylim=(.998,1.126))
    z=[r for r in data if r['design']=='lossless']
    bx.plot(t,(col(z,'full')-col(z,'trial'))/t**2,color=rust,label='Fixed design')
    bx.axhline(57121/370976,ls='--',color=ink,label='Leading coefficient')
    bx.set(ylabel=r'Cost difference divided by $r^2$')
    for p in (ax,bx):
        p.set(xlim=(0,.12),xticks=[0,.03,.06,.09,.12],xlabel='Signal amplitude $r$')
        strip(p)
        p.legend(loc='upper left')
    ax.set_title('(a)  Adjusting all three rates',loc='left',color=ink,pad=6)
    bx.set_title('(b)  Keeping 3, 6 and 12',loc='left',color=ink,pad=6)
    save(fig,'retune','Perturbation theory and physical two-mode trials')
if __name__=='__main__':
    readings()
    frontier()
    low()
    tuning()
