"""Figures for the decision-time problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
from fractions import Fraction
import numpy as np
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


def Q(t):return float(Fraction(t))

def records():
    ts=read("comparisons")
    ts.append(next(r for r in read("envelopes") if r['view']=='full'))
    fig=plt.figure(figsize=(3.41,1.98))
    ax=fig.add_axes([.34,.234,.625,.63])
    ax.set_xlim(.178,.45);ax.set_ylim(-.63,4.65)
    ax.set_xticks([.2,.25,.3,.35,.4,.45])
    ax.set_xticklabels(['.20','.25','.30','.35','.40','.45'])
    ax.grid(axis="x",color=light,lw=.65)
    names=['Fixed level','Original pair','Best mixture','Stripped','Stamped / full']
    ax.set_yticks(range(4,-1,-1),names)
    ax.tick_params(axis='y',pad=4,length=0)
    ax.spines['left'].set_visible(False)
    for j,(r,col) in enumerate(zip(ts,[muted,muted,rust,plum,sea])):
        a,b=Q(r['low']),Q(r['high']);z=4-j
        ax.plot([.18,a],[z,z],color=col,alpha=.20,lw=5,solid_capstyle='butt')
        if j<3:
            ax.plot(a,z,"o",color=col,ms=4.)
            s=f"{a:.5f}"
        else:
            ax.plot([a,b],[z,z],color=col,lw=2.4)
            ax.plot([a,b],[z,z],"|",color=col,ms=6,mew=1.25)
            s=f"{np.floor(a*1e5)/1e5:.5f}–{np.ceil(b*1e5)/1e5:.5f}"
        ax.text(a-.013 if j<4 else b+.013,z,s,ha="right" if j<4 else "left",
                va="center",fontsize=7.3,color=col,fontweight='bold',bbox=dict(fc='white',ec='none',pad=.45))
    ax.set_xlabel('Mean laboratory time',labelpad=2)
    fig.text(.02,.942,'Same error budget, different records',weight='bold',fontsize=9)
    save(fig,'records','Decision time for a 20 percent error budget')

def boundary():
    r=[d for d in read('slices') if d['n']=='256']
    fig,ax=plt.subplots(2,1,figsize=(3.41,2.93),sharex=True,
                        gridspec_kw={"height_ratios":[1.,1.4]})
    fig.subplots_adjust(left=.178,bottom=.162,top=.888,right=.955,hspace=.16)
    for which,name,col in [('axis','Axis',rust),('diagonal','Diagonal',sea),('far_edge','Far side',plum)]:
        ds=[v for v in r if v['line']==which]
        x=np.array([float(v["y"]) for v in ds])
        z=np.array([float(v["r"]) for v in ds])
        a=np.array([float(v["midpoint"]) for v in ds])
        ax[0].plot(x,z,color=col,lw=1.12)
        ax[1].plot(x,a,color=col,lw=1.32,label=name)
    ax[0].set_yscale('log')
    ax[0].set_yticks([.125,1,10,100,1000],['⅛','1','10','100','1k'])
    ax[0].set_ylim(.072,1550);ax[0].set_ylabel('Local price',labelpad=2)
    ax[0].text(.96,.79,'(a)',ha='right',transform=ax[0].transAxes,weight='bold')
    ax[1].set_ylim(-.2,6.25);ax[1].set_yticks([0,2,4,6])
    ax[1].set_ylabel('Evidence level',labelpad=4)
    ax[1].set_xlabel('Transverse position  $y$',labelpad=1.5)
    ax[1].axhline(np.log(4),color=muted,lw=.8,ls=(0,(3,2)))
    ax[1].text(.955,.29,'log 4',color=muted,ha='right',transform=ax[1].transAxes,fontsize=7)
    ax[1].text(.96,.04,'(b)',ha='right',transform=ax[1].transAxes,weight='bold')
    for a in ax:
        a.set_xlim(0,.5)
        a.grid(axis='y',color=light,lw=.5)
        a.set_xscale('asinh',linear_width=.012)
        a.set_xticks([0,.01,.03,.1,.25,.5],['0','.01','.03','.10','.25','.50'])
        a.tick_params(length=2.5)
    ax[0].legend(*ax[1].get_legend_handles_labels(),loc="lower center",bbox_to_anchor=(.49,1.01),
                  fontsize=7.2,handlelength=1.5,ncol=3,handletextpad=.5,labelspacing=.34,
                  frameon=True,framealpha=.95,edgecolor='none',borderpad=.35)
    save(fig,'boundary','Local price and the reconstructed stopping surface at penalty 1.425')

def cert():
    fig,ax=plt.subplots(2,1,figsize=(3.41,3.19))
    fig.subplots_adjust(left=.174,bottom=.14,top=.932,right=.966,hspace=.56)
    pp=read("panels")
    for i,(a,v,col) in enumerate(zip(ax,['full','stripped'],[sea,plum])):
        r=next(x for x in read("envelopes") if x['view']==v)
        low=Q(r['low']);high=Q(r['high'])
        a.axhspan(low,high,alpha=.13,color=col,lw=0)
        a.axhline(low,color=col,lw=.7)
        a.axhline(high,color=col,lw=.7)
        a.grid(axis='y',color=light,lw=.5)
        for p in (s for s in pp if s['view']==v):
            a.plot([Q(p['left']),Q(p['right'])],[Q(p['upper'])]*2,color=col,lw=1.4,
                   solid_capstyle='butt')
        dots=[('lb_nano','^','lower','lower'),('ub_nano','v','upper','upper')]
        for k,m,s,f in dots:
            d=read(f if i else 'continuous')
            d=[t for t in d if int(t['n'])!=128 and not(i and t['n']=='1024')]
            x=[float(t['L'])/1000 for t in d]
            y=[int(t[k])/1.e9 for t in d]
            a.scatter(x,y,color=rust if k=='lb_nano' else ink,marker=m,s=12,zorder=6)
        a.set_title(['(a)  Stamped or full record','(b)  Stripped record'][i],fontsize=8.7,
                    loc='left',color=ink,pad=2.4)
        a.set_ylabel(r'$I(\lambda)-\lambda/5$',labelpad=2)
        a.set_xlabel('Penalty  $\\lambda$',labelpad=1.)
        a.tick_params(length=2.6,pad=2)
    ax[0].set_ylim(.202,.2085);ax[0].set_yticks([.202,.204,.206,.208],['.202','.204','.206','.208'])
    ax[0].set_xticks([1.305,1.365,1.425,1.485,1.545])
    ax[1].set_ylim(.3709,.37335);ax[1].set_yticks([.371,.372,.373],['.371','.372','.373'])
    ax[1].set_xticks([1.26,1.27,1.28,1.29,1.30,1.31])
    save(fig,'certification','Enclosing both concave maxima by extrapolated secants')

if __name__=="__main__":
    records();boundary();cert()
