"""Figures for the simultaneous current reversal problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
import math
import numpy as np
from fractions import Fraction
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


def style(ax,title):
    ax.set_title(title,loc='left',color=ink,pad=6)
    ax.grid(axis='y',color=light,lw=.64)
    ax.tick_params(length=3,pad=3)

def envelope():
    fig,axs=plt.subplots(2,1,figsize=(3.48,3.82))
    fig.subplots_adjust(left=.137,bottom=.108,top=.94,right=.965,hspace=.76)
    a,b=axs
    style(a,'a   Universal bounds')
    rows=read('limits')[:27]
    n=np.array([int(r['n']) for r in rows])
    old=np.array([int(r['upper_old']) for r in rows])
    hi=np.array([float(Fraction(r['upper'])) for r in rows])
    lo=np.array([int(r['lower']) for r in rows])
    a.fill_between(n,lo,hi,color='#cde9e4')
    a.plot(n,old,ls=(0,(3,2)),lw=1.15,c=muted,label='Item 06')
    a.plot(n,hi,color=sea,label='Upper')
    a.plot(n,lo,color=ink,label='Lower')
    a.set(xlim=(4,30),ylim=(0,60),xticks=[4,10,15,20,25,30],
          yticks=[0,20,40,60],xlabel='States  $n$',ylabel='Factor  $K_n$')
    a.text(8,43,'$2n-3$',color=muted,ha='left')
    a.annotate('',(16.6,30.2),(13,42),arrowprops={'arrowstyle':'-','color':muted,'lw':.7})
    a.text(27,43,'$U_n$',color=sea,ha='left')
    a.text(25,11,'$n-2$',color=ink,ha='left')
    style(b,'b   Finite lower tests')
    for n,c,mark in [(9,sea,'o'),(7,ink,'s'),(5,plum,'^'),(4,rust,'D')]:
        rows=[r for r in read('witness') if int(r['n'])==n and r['s']=='3' and
              r['extra']=='0' and r['fast']=='1' and r['power']!='30']
        x=[int(r['power']) for r in rows]
        y=[float(r['weighted_lo']) for r in rows]
        b.plot(x,y,lw=1.24,c=c,marker=mark,markersize=2.4,markevery=2)
        b.text(640,n-2,'$n='+str(n)+'$',ha='left',va='center',size=8,color=c)
    b.set(xscale='log',xlim=(1,1620),ylim=(.85,7.4),yticks=[1,3,5,7],
          xlabel=r'Bias exponent  $p=\log_{10}z$',ylabel='Test for  $H/S$')
    b.xaxis.set_major_locator(FixedLocator([1,4,16,64,256]))
    b.xaxis.set_major_formatter(FuncFormatter(lambda x,pos:str(int(x))))
    b.xaxis.set_minor_locator(NullLocator())
    save(fig,'envelope','Universal bounds and finite lower tests')

def network():
    fig,(a,b)=plt.subplots(2,1,figsize=(3.48,3.28),gridspec_kw={'height_ratios':[.92,1]})
    fig.subplots_adjust(left=.149,bottom=.131,top=.936,right=.96,hspace=.49)
    a.set_title('a   Two measured edges',loc='left',color=ink,pad=2)
    a.set(xlim=(-.38,4.38),ylim=(-.98,1.34))
    a.set_aspect('equal',adjustable='box')
    pts={0:(0,.10),1:(2,1.02),2:(4,.10),3:(1.18,-.72),4:(2.82,-.72)}
    def link(i,j,c):
        a.add_patch(patches.FancyArrowPatch(pts[i],pts[j],shrinkA=6.7,shrinkB=7.2,
                arrowstyle='-|>',linewidth=1.54,mutation_scale=9,color=c))
    link(0,1,sea)
    link(1,2,sea)
    link(2,0,rust)
    for i,j in [(0,3),(3,4),(4,2)]:
        link(i,j,ink)
    for k,(x,y) in pts.items():
        color=sea if k<=2 else ink
        a.add_patch(patches.Circle((x,y),.168,facecolor='white',edgecolor=color,lw=1.25))
        a.text(x,y,str(k),ha='center',va='center',color=color,weight='bold',size=8.5)
    for i in [0,1]:
        a.text(1+2*i,.86,'$J$',ha='center',va='center',color=sea)
    a.text(2,.30,'fast  $z$',ha='center',va='center',color=rust)
    a.text(2,-.45,'slow  $1$',ha='center',va='center',color=ink)
    a.set_axis_off()
    style(b,'b   Information from a marker')
    for k,color,lab in [('3',ink,'Site 3'),('0',sea,'Site 0')]:
        rows=[r for r in read('probes') if r['k']==k]
        x=[float(Fraction(r['t_over_h'])) for r in rows]
        y=[float(r['gain_lo']) for r in rows]
        b.plot(x,y,c=color,marker='o' if k=='3' else 's',markersize=2.7,markevery=8,label=lab)
    b.set(xscale='log',xlim=(1.e-6,1.e6),ylim=(-5,110),yticks=[0,50,100],
          xlabel=r'Marker strength  $t/h_k$',ylabel=r'Gain  $\Delta R$')
    b.set_xticks([1.e-6,1.e-3,1,1.e3,1.e6])
    b.xaxis.set_minor_locator(NullLocator())
    b.legend(loc='upper left',borderaxespad=.15)
    save(fig,'transfer','Current routes and a local marker')
def diagnostics():
    fig,(a,b)=plt.subplots(1,2,figsize=(7,2.35))
    fig.subplots_adjust(left=.09,right=.984,top=.86,bottom=.20,wspace=.40)
    style(a,'a   Failure of a static estimate')
    rs=[r for r in read('obstruction') if r['power']=='5']
    x=np.array([int(r['n']) for r in rs])
    y=[float(r['dual_R_lo']) for r in rs]
    a.plot(x,x-1,ls='--',label=r'$n-1$',lw=1.15,c=rust)
    a.plot(x,(x*x+8)/12,label='Limit',lw=1.36,c=ink)
    a.plot(x,y,'o',label=r'Test at $10^{-5}$',ms=4,mec=sea,mew=1,mfc='white')
    a.set(xlim=(3.5,24.45),ylim=(0,53),xticks=[4,8,12,16,20,24],
          xlabel='States  $n$',ylabel=r'Cost ratio  $C_F/R$')
    a.legend(loc='upper left',borderaxespad=.18)
    style(b,'b   Holding masses and a field test')
    rs=[r for r in read('spectra') if r['root_slope_ratio']]
    x=[int(r['n']) for r in rs if r['case']=='25']
    b.plot(x,[float(r['hit_cap'])/float(r['S']) for r in rs if r['case']=='25'],
           lw=1,ls='--',c=muted,label='Hit upper')
    for q,m,c in [(4,'s',sea),(2,'^',plum),(1,'o',rust)]:
        y=[float(r['line'])/float(r['S']) for r in rs if int(r['case'])==24+q]
        b.plot(x,y,lw=1.28,c=c,marker=m,ms=3.4,label='Mass '+str(q))
    b.set(xlim=(3.92,7.08),ylim=(1.09,2.75),xticks=x,
          xlabel='States  $n$',ylabel=r'Bounds on  $H/S$')
    b.legend(loc='upper left',borderaxespad=.12,fontsize=7.6,labelspacing=.19,handlelength=1.7)
    save(fig,'diagnostics','Separate static and spectral tests')
if __name__=='__main__':
    envelope()
    network()
    diagnostics()
