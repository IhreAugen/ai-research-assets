"""Figures for the exponential movie ceiling. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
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
def meta(name):
    return json.loads((ROOT/(name+'.json')).read_text(encoding='utf8'))
def save(fig,name,title):
    fig.savefig(ROOT/(name+'.pdf'),metadata={'Title':title,'Creator':'figure.py',
                'CreationDate':None,'ModDate':None})
    fig.savefig(ROOT/(name+'.png'),metadata={'Software':'figure.py'})
    plt.close(fig)


def val(x):
    return float(Q(x))
def grid(ax):
    ax.grid(axis='y',color=light,lw=.65)
    ax.tick_params(length=3,pad=3)
def ceilings():
    rows=sorted((row for row in read('bounds') if row['x']=='1' and
                 1.01<=val(row['M'])<=2.5),key=lambda row:val(row['M']))
    x=np.array([val(row['M']) for row in rows])
    b=np.array([float(row['error_percent_lo']) for row in rows])
    c=np.array([float(row['error_percent_hi']) for row in rows])
    fig,ax=plt.subplots(figsize=(3.38,2.34))
    fig.subplots_adjust(left=.173,bottom=.21,right=.963,top=.955)
    grid(ax)
    ax.fill_between(x,b,c,color='#c4e4de')
    ax.axhline(25,color=muted,linestyle=(0,(3,2)),lw=1)
    ax.plot(x,c,color=sea,lw=1.65)
    ax.plot(x,b,color=ink,lw=1.35)
    ax.set_xlim(1,2.5)
    ax.set_ylim(21,25.45)
    ax.set_xticks([1,1.5,2,2.5])
    ax.set_yticks([21,22,23,24,25])
    ax.set_ylabel('Optimal error (%)',labelpad=3)
    ax.set_xlabel(r'Dissipation ratio  $M=xs/2$',labelpad=3)
    ax.text(1.05,25.1,'No entropy constraint',fontsize=7.8,color=muted)
    ax.annotate('Cap',xy=(1.16,c[np.argmin(abs(x-1.16))]),xytext=(1.045,24.38),
                fontsize=7.7,color=sea,arrowprops={'arrowstyle':'-','color':sea,'lw':.75})
    ax.annotate('Three-state ring',xy=(1.39,b[np.argmin(abs(x-1.39))]),xytext=(1.61,22.96),
                fontsize=7.7,color=ink,arrowprops={'arrowstyle':'-','color':ink,'lw':.75})
    ax.text(2.42,21.45,r'$x=1$',ha='right',color=muted,fontsize=8.5)
    save(fig,'ceiling_band','Error ceiling under a finite dissipation budget')

def tail():
    rows=sorted((r for r in read('bounds') if r['x']=='1' and val(r['M'])>=1.01),
                key=lambda r:val(r['M']))
    t=np.array([val(r['M']) for r in rows])
    v=lambda tag: np.array([float(r[tag]) for r in rows])
    up=50*(v('gain_hi')+v('width_hi'))
    lo=50*v('gain_lo')
    fig,ax=plt.subplots(figsize=(3.38,2.25))
    fig.subplots_adjust(left=.176,bottom=.221,right=.97,top=.965)
    grid(ax)
    ax.fill_between(t,lo,up,color='#f4dcca')
    ax.plot(t,up,color=rust,lw=1.4)
    ax.plot(t,lo,color=ink,lw=1.4)
    ax.plot(t,12.5*np.exp(-2*t),color=muted,lw=1.,ls='--')
    ax.set_yscale('log')
    ax.yaxis.set_minor_locator(NullLocator())
    ax.set_xticks([1,2,3,4])
    ax.set_xlim(1,4.12)
    ax.set_ylim(.001,6.2)
    ax.set_yticks([.001,.01,.1,1.])
    ax.set_yticklabels(['0.001','0.01','0.1','1'])
    ax.set_xlabel(r'Dissipation ratio  $M$',labelpad=3)
    ax.set_ylabel('Gap (percentage points)',labelpad=2,fontsize=8.5)
    ax.annotate('Ring',xy=(1.65,up[np.argmin(abs(t-1.65))]),xytext=(2.08,1.6),fontsize=8,
           color=rust,arrowprops={'arrowstyle':'-','color':rust,'lw':.8})
    ax.annotate('Guaranteed',xy=(1.9,lo[np.argmin(abs(t-1.9))]),xytext=(1.06,.012),fontsize=7.8,
           color=ink,arrowprops={'arrowstyle':'-','color':ink,'lw':.8})
    ax.text(4.,1.2,r'$x=1$',color=muted,fontsize=8,ha='right')
    ax.text(4.,.42,r'$12.5\,e^{-2M}$',color=muted,fontsize=8,ha='right')
    save(fig,'gap_decay','Gap to the unpriced error ceiling at fixed precision')

def complexity():
    rows=read('modulus')
    fig,(a,b)=plt.subplots(1,2,figsize=(6.9,2.67))
    fig.subplots_adjust(left=.095,bottom=.193,right=.974,top=.85,wspace=.34)
    for ax in (a,b):grid(ax)
    for m,s,col,ls in [('1/3','21/10',rust,'-'),('1/2','2',sea,'-'),('1/3','4',ink,'--')]:
        data=[r for r in rows if r['m']==m and r['s']==s]
        a.loglog([int(r['n']) for r in data],[min(1,val(r['width'])) for r in data],
            label=f'$m={m},\\ s={val(s):g}$',color=col,ls=ls,lw=1.5)
    a.set_title('(a)  Full program, proved width',loc='left')
    a.set_ylabel(r'Width bound on $b$')
    a.set_xlabel(r'Resolution $n$',labelpad=1)
    a.set_xticks([10,1e3,1e5,1e7])
    a.set_yticks([1.,.01,.0001,.000001])
    a.legend(loc='lower left',fontsize=7,handlelength=1.8)
    data=meta('programs')
    b.set_title('(b)  Restricted programs, solved',loc='left')
    b.set_ylabel(r'Overlap $b$')
    b.set_xlabel(r'Resolution $n$',labelpad=2)
    for i,tag in enumerate(['value','global_lower_b']):
        v=[val(r[tag]) for r in data]
        b.scatter([r['n'] for r in data],v,s=24,marker=['s','o'][i],color=[muted,sea][i],
                  label=['Restricted objective','Certified lower value'][i])
    ref=next(r for r in read('bounds') if r['x']=='2' and r['M']=='2')
    b.axhline(val(ref['ring_lo']),color=ink,ls='--',lw=1.1,label='Ring')
    b.set_xticks([3,6,10,16,24])
    b.set_ylim(0,.86)
    b.set_xlim(1,26)
    b.legend(fontsize=7,loc='lower right',borderaxespad=.2,handlelength=1.35)
    save(fig,'finite_programs','Finite approximation theorem and six restricted examples')

def draw_blocks():
    fig,ax=plt.subplots(figsize=(3.38,1.65))
    fig.subplots_adjust(left=.006,right=.994,top=.99,bottom=.02)
    ax.set(xlim=(0,10),ylim=(0,4.8))
    ax.axis('off')
    ax.text(.16,4.34,'Internal movie',fontsize=8.35,weight='bold')
    ax.text(9.8,4.34,'cuts at rate $n$',ha='right',fontsize=8,color=muted)
    cuts=[.23,2.64,4.06,7.85,9.78]
    cols=[ink,sea,rust,plum]
    pts=[.24,1.,1.45,1.92,2.64,3.44,4.06,5.,6.,6.25,7.85,8.9,9.78]
    vals=[3.43,3.73,3.26,3.69,3.46,3.14,3.63,3.22,3.54,3.79,3.51,3.06,3.56]
    for i,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
        idx=[j for j,x in enumerate(pts) if lo<=x<=hi]
        ax.plot(np.array(pts)[idx],np.array(vals)[idx],lw=1.6,color=cols[i])
    for x in cuts:
        ax.plot([x,x],[2.89,4.04],lw=.9,color=muted,ls=(0,(2,1)))
    ax.text(.16,2.19,'External events',fontsize=8.35,weight='bold')
    ax.text(9.8,2.19,r'rate $n-1$',ha='right',fontsize=8,color=muted)
    ax.plot([.23,9.77],[1.32,1.32],c=muted,lw=.85)
    for i,x in enumerate([1.2,3.65,5.72,8.97]):
        ax.plot(x,1.32,'o',ms=6.3,mec='white',mew=.7,color=cols[i])
        ax.text(x,.52,r'$S_'+str(i+1)+'$',color=cols[i],fontsize=8,ha='center')
    ax.annotate(r'stop',xy=(7.46,1.28),xytext=(7.46,.36),ha='center',color=ink,fontsize=7.4,
                arrowprops={'arrowstyle':'-|>','color':ink,'lw':.75})
    save(fig,'random_blocks','Independent internal cuts and external event times')

if __name__=='__main__':
    ceilings()
    tail()
    complexity()
    draw_blocks()
