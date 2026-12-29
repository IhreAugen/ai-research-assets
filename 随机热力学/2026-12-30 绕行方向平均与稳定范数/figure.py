"""Figures for the mean winding problem. All quantitative curves use saved tables."""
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


def col(data,k):
    return np.array([(float(r[k+'_lo'])+float(r[k+'_hi']))/2 for r in data])
def pane(a,t):
    a.set_title(t,loc='left',color=ink,pad=6)
    a.grid(axis='y',color=light,lw=.6)
def regular(a):
    a.set_xlim(-4,10)
    a.set_xticks([-4,-2,0,2,4,6,8,10],['1/16','1/4','1','4','16','64','256','1024'])
    a.set_xlabel(r'Scaled speed  $v/\sqrt{\pi p}$')
def bounds():
    table=read('speed')
    f,axes=plt.subplots(1,2,figsize=(7.02,2.45))
    f.subplots_adjust(left=.076,right=.98,top=.84,bottom=.228,wspace=.26)
    for p,color,style in ((2,sea,'-'),(4,rust,'--'),(16,plum,':')):
        d=[u for u in table if int(u['genus'])==p]
        x=np.array([int(u['index'])/8 for u in d])
        for ax,k in zip(axes,('fraction','alpha')):
            ax.plot(x,col(d,k),label=f'$p={p}$',color=color,ls=style,lw=1.8)
    a,b=axes
    pane(a,'A   Trial excess above the stable term')
    pane(b,'B   Optimal smoothing in this family')
    a.set(yticks=[0,.25,.5,.75,1],ylim=(-.04,1.04),ylabel=r'$(U_p-C_pv^2/2)/R_p$')
    a.legend(loc='lower right',handlelength=2.4)
    b.set(yticks=[1/3,.375,.417,.46,.5],yticklabels=['1/3','.375','.417','.46','1/2'],
          ylabel=r'$\pi p t_*/v^2$',ylim=(.326,.506))
    for a in axes:regular(a)
    save(f,'crossover','Universal trial excess and unique smoothing scale')

def floors():
    d=[u for u in read('speed') if u['genus']=='2' and -24<=int(u['index'])<=40]
    w=col(d,'speed')**2
    f,a=plt.subplots(figsize=(3.36,2.19))
    f.subplots_adjust(left=.17,right=.978,top=.944,bottom=.226)
    pane(a,'')
    for k,lab,c,lin in [('gap','Curvature trial',sea,'-'),('centered_gap','Centered trial',rust,'--')]:
        a.plot(np.sqrt(w),200*col(d,k)/w,color=c,lw=1.8,ls=lin,label=lab)
    C=col(read('constants'),'stable_second')[0]
    a.axhline((1-C)*100,color=ink,ls=':',lw=1)
    a.text(.345,10.08,'Stable limit',color=ink,va='top',fontsize=8)
    a.set_xscale('log',base=2)
    a.set_xticks([.5,1,2,4,8,16,32,64],['½','1','2','4','8','16','32','64'])
    a.set(yticks=[0,2,4,6,8,10],ylim=(-.25,11.1),xlim=(.31,81),
          ylabel='Guaranteed deficit (%)',xlabel=r'Speed  $v$  at genus two')
    a.legend(loc='center left',bbox_to_anchor=(-.012,.605),borderpad=.2,handlelength=1.8)
    save(f,'deficit','Lower bounds on the relative shortfall from the Gaussian prediction')

def patch():
    d=read('transport')
    f,(a,b)=plt.subplots(1,2,figsize=(7.03,2.54),gridspec_kw={'width_ratios':[1.13,1]})
    f.subplots_adjust(left=.026,right=.982,top=.825,bottom=.212,wspace=.385)
    pane(a,'A   Follow a divergence-free current')
    a.axis('off')
    a.set_xlim(-1.15,19.7)
    a.set_ylim(-4.3,4.3)
    a.plot([0,19],[0,0],lw=.7,ls=':',color=muted)
    a.add_patch(patches.Circle((0,0),.47,ec=ink,fc=light,lw=1))
    a.annotate("seam",xy=(0,-.55),xytext=(-.82,-2.7),color=ink,arrowprops={'color':ink,'arrowstyle':'-','lw':.7})
    for n,c in [(1,rust),(2,plum),(3,sea)]:
        a.add_patch(patches.Rectangle((n*n,-n),n*n,2*n,ec=c,fc=c+'22',lw=1.2))
        a.annotate('',xy=(1.91*n*n,0),xytext=(1.09*n*n,0),arrowprops={'color':c,'arrowstyle':'->','lw':1})
    a.annotate('',xy=(18,-3.55),xytext=(9,-3.55),arrowprops={'arrowstyle':'<->','color':ink,'lw':.75})
    a.text(13.5,-3.95,r'$\ell=Vs^2$',ha='center',va='top')
    a.annotate('',xy=(18.62,3),xytext=(18.62,0),arrowprops={'arrowstyle':'<->','color':ink,'lw':.75})
    a.text(19.1,1.5,r'$s$',va='center')
    a.text(.7,3.1,'longitudinal scale grows faster',color=muted,fontsize=8)
    a.text(13.5,1.25,r'$x$ along $D_i$',c=sea,ha='center')
    x=np.array([math.log2(int(r['V'])/64) for r in d])
    b.plot(x,col(d,'radial_loss'),ls='--',c=rust,label=r'Radial $\sqrt{\log(V/64)}$')
    b.plot(x,col(d,'integrated'),c=sea,label='Transport integral')
    pane(b,'B   Cost of connecting the scales')
    b.set_xticks([0,14,28,42,56])
    b.set(ylim=(-.2,7),xlim=(0,56),xlabel=r'Range of scales  $\log_2(V/64)$',ylabel='Scale factor')
    b.legend(loc='upper left',handlelength=1.7,borderpad=.1)
    save(f,'strips','A moving patch and the integrable transport loss')
if __name__=='__main__':
    bounds()
    floors()
    patch()
