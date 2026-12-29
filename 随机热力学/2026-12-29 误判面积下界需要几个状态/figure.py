"""Figures for the clock-size problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
import math
import numpy as np
from flint import arb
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

def edge(ax,a,b,rad=0.,color=sea,dash=False,width=1.6):
    ax.add_patch(patches.FancyArrowPatch(a,b,arrowstyle='-' if dash else '-|>',
          connectionstyle='arc3,rad='+str(rad),shrinkA=5.4,shrinkB=5.4,mutation_scale=10.5,
          linewidth=width,linestyle='--' if dash else '-',color=color,zorder=1))
def nodes(ax,pts):
    x,y=zip(*pts)
    ax.scatter(x,y,facecolor='white',edgecolor=ink,s=87,lw=1.65,zorder=3)
def cycle(ax,pts,ring=False):
    for a,b in zip(pts,pts[1:]+pts[:1]):
        edge(ax,a,b,.62 if ring else 0)
def layout():
    fig,axes=plt.subplots(2,2,figsize=(7.3,3.85))
    fig.subplots_adjust(left=.16,right=.992,bottom=.12,top=.835,wspace=.09,hspace=.12)
    for row in axes:
        for a in row:
            a.set_xlim(-2.1,2.1)
            a.set_ylim(-1.235,1.085)
            a.set_aspect('equal')
            a.axis('off')
    fig.text(.36,.944,'Distinct channel labels',ha='center',fontsize=10,fontweight='bold')
    fig.text(.78,.944,'Simple graph',ha='center',fontsize=10,fontweight='bold')
    fig.text(.36,.885,'Parallel jumps are resolved',ha='center',color=muted)
    fig.text(.78,.885,'One channel per pair',ha='center',color=muted)
    fig.add_artist(Line2D([.028,.977],[.85,.85],transform=fig.transFigure,color=light,lw=1))
    fig.add_artist(Line2D([.028,.977],[.48,.48],transform=fig.transFigure,color=light,lw=1))
    fig.add_artist(Line2D([.57,.57],[.13,.965],transform=fig.transFigure,color=light,lw=1))
    fig.text(.027,.693,'Area or',fontweight='bold',fontsize=9.2)
    fig.text(.027,.63,r'$x<x_*$',fontsize=11)
    fig.text(.027,.36,'Random end',fontweight='bold',fontsize=9.2)
    fig.text(.027,.294,r'$x\geq x_*$',fontsize=11)
    a=axes[0,0]
    left=[(-1.83,.2),(-.5,.2)]
    right=[(.5,.2),(1.83,.2)]
    cycle(a,left,True);cycle(a,right,True)
    edge(a,left[1],right[0],color=muted,dash=True)
    nodes(a,left+right)
    a=axes[0,1]
    left=[(-1.63,-.51),(-.50,.19),(-1.63,.86)]
    right=[(.50,.19),(1.63,-.51),(1.63,.86)]
    cycle(a,left);cycle(a,right)
    edge(a,left[1],right[0],color=muted,dash=True)
    nodes(a,left+right)
    a=axes[1,0]
    u=[(-.94,.2),(.94,.2)]
    cycle(a,u,True)
    edge(a,u[1],u[0],color=rust,width=1.7)
    nodes(a,u)
    a=axes[1,1]
    u=[(-1.10,.20),(0,-.55),(1.10,.20),(0,.90)]
    cycle(a,u);edge(a,u[2],u[0],color=rust,width=1.7)
    nodes(a,u)
    for a,(letter,n,j) in zip(axes.ravel(),[('a',4,5),('b',6,7),('c',2,3),('d',4,5)]):
        a.text(0,-.985,f'({letter})  {n} states, {j} channels',fontsize=9,ha='center',
               va='center',fontweight='bold')
    fig.legend(handles=[Line2D([],[],color=sea,lw=2,label='Net ring current'),
            Line2D([],[],color=muted,lw=1.6,ls='--',label='Balanced bridge'),
            Line2D([],[],color=rust,lw=2,label='Rare return')],
            ncol=3,loc='lower center',bbox_to_anchor=(.54,.015),columnspacing=2.9)
    save(fig,'architectures','State and channel minima in the two regimes')

def ticks(a,vs,axis='x',style='ordinary'):
    target=a.xaxis if axis=='x' else a.yaxis
    target.set_major_locator(FixedLocator(vs))
    target.set_minor_locator(NullLocator())
    if style=='powers':
        target.set_major_formatter(FuncFormatter(lambda x,pos:r'$10^{%d}$'%round(math.log10(x))))
    else:
        target.set_major_formatter(FuncFormatter(lambda x,pos:f'{x:g}'))

def panels(titles):
    fig,(a,b)=plt.subplots(1,2,figsize=(7.36,3.00))
    fig.subplots_adjust(left=.106,right=.974,bottom=.187,top=.849,wspace=.355)
    for i,ax in enumerate((a,b)):
        ax.set_title('('+chr(97+i)+')  '+titles[i],loc='left',pad=10,color=ink)
        ax.grid(axis='y',color=light,lw=.65)
    return fig,a,b

def calibrated():
    fig,a,b=panels(['Fixed entropy and clock cost','Exclusion by graph size'])
    rows=read('path')
    target=meta('certificates')
    lower=float(target['calibration']['tau_min'][0])
    mid=(.58+lower)/2
    t=float(target['calibration']['bias_at_upper'][0])
    a.axhline(.58,lw=.8,color=muted,ls='--')
    a.axhline(lower,lw=.8,color=muted,ls='--')
    a.text(.083,.5808,'Upper endpoint',fontsize=7.9,color=muted)
    a.text(.213,lower+.0013,'Infimum',fontsize=7.9,color=muted)
    for r,c in [(2,sea),(3,plum)]:
        pts=[v for v in rows if int(v['ring'])==r]
        x=np.array([float(v['bias']) for v in pts])
        y=np.array([float(v['area']) for v in pts])
        a.plot(x,y,color=c,label=f'{2*r} states',lw=1.65,ls='-' if r==2 else '--')
        k=float(target['models'][str(r)]['1/2']['bias'][0])
        a.scatter([k],[mid],s=22,zorder=4,facecolor=c,edgecolor='white',lw=.65)
        a.vlines(k,lower,mid,color=c,lw=.8,ls=':')
    a.scatter([0,t],[lower,.58],s=30,facecolor=['white',ink],edgecolor=ink,lw=1.1,zorder=5)
    a.text(.018,mid+.0012,'Same midpoint',fontsize=8.)
    a.hlines(mid,0,.417,color=muted,lw=.7,ls=':',zorder=1)
    a.set(xlim=(-.014,.64),ylim=(.535,.5855),xlabel=r'Bias $\epsilon$',ylabel=r'Error area $\tau$')
    ticks(a,[0,.15,.3,.45,.6]);ticks(a,[.54,.55,.56,.57,.58],'y')
    a.legend(loc='upper left',bbox_to_anchor=(.01,.91),handlelength=2.,labelspacing=.25)
    q=read('tiny')
    rows=[v for v in q if v['ring']=='2']
    x=np.array([float(arb(v['bias'])) for v in rows])
    y=np.array([float(arb(v['gap'])) for v in rows])
    g=np.array([float(arb(v['gap'])) for v in q if v['ring']=='3'])
    b.loglog(x,y,color=sea,marker='o',mfc=sea,ms=4,lw=1.35,zorder=3)
    b.loglog(x,g,color=plum,marker='o',mfc='none',mec=plum,ms=6,lw=0,zorder=4)
    for n,c,yoff,name in [(3,sea,4.,'At most 3 labelled states'),(5,plum,.013,'At most 5 simple states')]:
        z=float(arb(target['thresholds'][str(n)]['area_gap']))
        b.axhline(z,color=c,lw=1,ls='--')
        b.text(1.25e-8,z*yoff,name,ha='left',color=c,fontsize=7.45,
            bbox={'facecolor':'white','edgecolor':'none','pad':.4})
    b.set(xlabel=r'Bias $\epsilon$',ylabel=r'Gap $\tau-\tau_{\min}$',
          ylim=(1e-26,1e-1),xlim=(4e-13,.3))
    ticks(b,[1e-12,1e-9,1e-6,1e-3,1e-1],style='powers')
    ticks(b,[1e-25,1e-20,1e-15,1e-10,1e-5],'y','powers')
    b.annotate('Both networks',xy=(1.e-9,y[6]),xytext=(1e-12,2e-10),fontsize=8.,
               arrowprops={'arrowstyle':'->','color':ink,'lw':.85})
    save(fig,'calibration','Error area and finite size exclusions')

def horizons():
    fig,a,b=panels(['Two contacts (detail)','Entropy on a rare channel'])
    data=meta('cutoff')
    l,u,p,q,wt,limit=map(lambda x:float(arb(x)),data['low']['contacts'])
    der=lambda s:2/math.sqrt(1-s)/(1+3*s)**1.5
    beta=(1-q+u*der(u)-(1-p+l*der(l)))/(u-l)/2
    tangent=1-p+l*der(l)
    x=np.linspace(.001,.999999,750)
    f=x*(1-np.sqrt((1-x)/(1+3*x)))
    fit=l*(1-p)+tangent*(x-l)+beta*(x-l)**2
    a.plot(x,f-fit,color=ink,lw=1.8)
    a.hlines(0,0,1,lw=.65,color=muted)
    a.scatter([l,u],[0,0],s=33,zorder=5,edgecolor=sea,facecolor='white',lw=1.8)
    a.set(xlim=(0,1),ylim=(-.00055,.0104),xlabel=r'Spectral coordinate $t$',
          ylabel=r'$F(t)-Q_2(t)$')
    for d,name in [(l,r'$l=0.1961$'),(u,r'$u=0.7742$')]:
        a.annotate(name,xy=(d,0),xytext=(d+(.035 if d==l else -.035),.0044),ha='center',fontsize=8.25,
               arrowprops={'arrowstyle':'->','color':sea,'lw':.8,'shrinkB':5})
    a.text(.5,.0082,r'$x=4,\quad k=2$',ha='center')
    ticks(a,[0,.2,.4,.6,.8,1]);ticks(a,[0,.003,.006,.009],'y')
    h=read('rare_flows')
    for n,c,mrk in [(2,sea,'o'),(4,plum,'s')]:
        y=[v for v in h if v['states']==str(n) and float(v['x'])==27]
        R=[float(v['R']) for v in y]
        I=[float(v['I']) for v in y]
        b.plot(R,I,color=c,label=f'{n} states',marker=mrk,ms=5.3,mfc='none' if n==4 else c,
               markeredgecolor=c,lw=1.3,ls='--' if n==4 else '-')
    b.set(xscale='log',yscale='log',xlim=(6.7,330),ylim=(.00019,.014),xlabel=r'Rare half-affinity $R$',
          ylabel=r'Rare net flow $I$')
    ticks(b,[8,16,32,64,128,256]);ticks(b,[.0003,.001,.003,.01],'y')
    b.text(45,.0063,r'$x=27$',ha='left')
    b.text(39,.0032,'Joint limit of\nentropy share 62.96%',fontsize=8.1,ha='left')
    b.legend(loc='lower left',labelspacing=.28)
    save(fig,'horizons','Two-contact and rare-channel examples')
if __name__=='__main__':
    layout()
    calibrated()
    horizons()
