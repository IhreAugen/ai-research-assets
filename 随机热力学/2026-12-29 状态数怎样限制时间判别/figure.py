"""Figures for the fixed-site problem. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
import numpy as np
from fractions import Fraction as Q
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import patches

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


def link(ax,p,q,colour=ink,lw=1.6,curve=0):
    ax.add_patch(patches.FancyArrowPatch(p,q,arrowstyle='-|>',shrinkA=9.4,shrinkB=9.4,
        mutation_scale=11,connectionstyle=f'arc3,rad={curve}',color=colour,lw=lw,zorder=2))

def node(ax,p,txt):
    ax.scatter(*p,s=270,facecolors='white',edgecolors=ink,lw=1.25,zorder=4)
    ax.text(*p,txt,ha='center',va='center',color=ink,size=8.7,zorder=5,fontweight='bold')

def net():
    data=read('movies')
    fig,xx=plt.subplots(1,3,figsize=(7.2,2.28))
    fig.subplots_adjust(left=.02,right=.98,wspace=.12,top=.85,bottom=.21)
    for i,(ax,tag,title) in enumerate(zip(xx,['single','bridge','four'],
                    ['One cycle','Two cycles','All six edges'])):
        ax.axis('off')
        ax.set_xlim(-1.28,1.28)
        ax.set_ylim(-1.12,1.12)
        ax.set_aspect('equal')
        h=next(q for q in data if q['model']==tag)
        eta=float(h['limit_lo'])
        ax.set_title('('+chr(97+i)+')  '+title,loc='center',pad=5,fontsize=10)
        ax.text(.5,-.155,'Leading share  '+(f'{100*eta:.2f}%' if i else '0%'),
                transform=ax.transAxes,ha='center',weight='bold',color=sea if i else muted,fontsize=9)
        ax.text(.5,-.28,['3 sites, 3 edges','4 sites, 5 edges','4 sites, 6 edges'][i],
                transform=ax.transAxes,ha='center',color=muted,fontsize=8.2)
        if not i:
            P=[(-.96,-.68),(0,.84),(.96,-.68)]
            for a,b in [(0,1),(1,2),(2,0)]:
                link(ax,P[a],P[b])
        elif i==1:
            P=[(-.98,-.69),(-.98,.69),(.98,.69),(.98,-.69)]
            for a,b,c in [(0,1,ink),(1,2,rust),(2,3,rust),(3,0,ink),(1,3,sea)]:
                link(ax,P[a],P[b],c)
        else:
            P=[(-1.04,-.73),(0,.84),(0,-.205),(1.04,-.73)]
            for a,b,c in [(0,1,plum),(0,2,sea),(1,2,rust),(1,3,sea),(2,3,plum),(3,0,ink)]:
                link(ax,P[a],P[b],c)
        for j,p in enumerate(P):
            node(ax,p,'ABCD'[j])
    save(fig,'topology','One extra edge can lower the probability of error')

def gains():
    data=read('movies')
    fig,ax=plt.subplots(figsize=(4.32,2.65))
    fig.subplots_adjust(left=.146,right=.803,top=.945,bottom=.212)
    for tag,c,mark,label in [('seven',ink,'o','7 sites'),('five',plum,'D','5 sites'),
                             ('four',sea,'^','4, full'),('bridge',rust,'s','4, sparse')]:
        s=[r for r in data if r['model']==tag and Q(r['x'])<=Q(1,4)]
        x=[float(Q(r['x'])) for r in s]
        z=[float(r['ratio_lo']) for r in s]
        ref=float(s[0]['limit_lo'])
        ax.axhline(ref,lw=.85,ls=(0,(3,3)),color=c,alpha=.8)
        ax.plot(x,z,color=c,marker=mark,ms=3.9,mec='white',mew=.4,lw=1.5)
        ax.text(.30,ref,label,color=c,va='center',fontsize=8.7,fontweight='bold')
    ax.set_xscale('log',base=2)
    ax.set_xlim(1/1250,.26)
    ax.set_ylim(0,1)
    ax.set_xticks([2.**(-j) for j in (10,8,6,4,2)],[r'$2^{-'+str(j)+'}$' for j in (10,8,6,4,2)])
    ax.set_yticks([0,.25,.5,.75,1],['0','.25','.50','.75','1'])
    ax.grid(axis='y',lw=.6,color=light)
    ax.set(xlabel=r'Expected jumps  $x$',ylabel=r'$(B_{\rm hom}-B)/(C_m x^3)$')
    save(fig,'short','Short-record gain at fixed size')

def finite():
    net=read('networks')
    lower={int(r['N']):float(r['error_percent_lower']) for r in read('penalty')}
    ring=next(q for q in read('movies') if q['model']=='single' and q['x']=='4')
    base=float(ring['error_percent_lo'])
    best={int(r['sites']):float(r['error_percent_hi']) for r in net if r['model'] in ('variable4','ring5','ring7')}
    floor=float(meta('continuum')[-1]['error_percent'][0])
    fig,ax=plt.subplots(figsize=(4.34,2.71))
    fig.subplots_adjust(left=.167,right=.929,top=.80,bottom=.213)
    ax.axhline(floor,color=rust,lw=.9,ls=(0,(4,3)))
    ax.text(3.98,5.475,'Feasible',color=sea,fontweight='bold',ha='left',va='center')
    ax.plot(3.84,5.475,'o',color=sea,ms=4.6)
    ax.text(5.34,5.475,'Lower bound',color=ink,fontweight='bold',ha='left',va='center')
    ax.plot(5.18,5.475,'_',color=ink,ms=9,mew=2)
    ax.plot(3,base,'D',color=ink,ms=5)
    ax.text(3,base-.022,'Exact',va='top',ha='center',color=ink,fontsize=8)
    for k,v in best.items():
        ax.plot([k,k],[lower[k],v],lw=3,color='#abced2',solid_capstyle='round')
        ax.plot(k,lower[k],'_',ms=11,mew=2,color=ink)
        ax.plot(k,v,'o',ms=5.6,color=sea)
        ax.text(k,v+.013,f'{v:.4f}',va='bottom',ha='center',fontsize=8.2,color=sea,fontweight='bold')
    ax.text(4.4,floor-.014,'Unrestricted   5.23747%',color=rust,va='top',fontsize=8.2,ha='center')
    ax.set(xlim=(2.52,7.55),ylim=(5.19,5.51),xticks=[3,4,5,7],xlabel='Number of sites',ylabel='Minimum error (%)')
    ax.set_yticks(np.arange(5.2,5.51,.05))
    ax.grid(axis='y',color=light,lw=.65)
    fig.text(.17,.905,r'$x=4,\quad m=2\tanh 1$',ha='left',color=ink,size=9.6)
    fig.text(.92,.905,'Simple networks',ha='right',color=ink,size=9.2,weight='bold')
    save(fig,'finite','Bounds and feasible networks at four expected jumps')
if __name__=='__main__':
    net()
    gains()
    finite()
