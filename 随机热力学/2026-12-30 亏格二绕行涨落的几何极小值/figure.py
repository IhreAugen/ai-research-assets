"""Figures for the genus-two minimum. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import json
import math
import numpy as np
from fractions import Fraction as R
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

def profile():
    fig,ax=plt.subplots(figsize=(3.5,2.15))
    fig.subplots_adjust(left=.16,right=.812,bottom=.224,top=.95)
    rows=read('slice')
    x=np.array([float(R(d['t'])) for d in rows])
    y=np.array([float(d['phi_lo']) for d in rows])
    top=np.array([float(d['phi_hi']) for d in rows])
    k=3*math.log(2)/4
    assert max(np.abs(top-y))<2.1e-14 and y.argmin()==120 and y[120]<=k<=top[120]
    ax.set_xlim(0,.5)
    ax.set_ylim(.504,.624)
    ax.set_xlabel(r'Phase parameter $t$',labelpad=1)
    ax.set_ylabel(r'Invariant $\varphi$',labelpad=2)
    ax.set_xticks([0,1/6,1/3,.5],['0','1/6','1/3','1/2'])
    ax.set_yticks([.52,.55,.58,.61])
    ax.grid(axis='y',color=light,linestyle='-',lw=.56)
    ax.axhline(k,ls=(0,(3,2)),lw=1,color=rust)
    ax.plot(x,y,color=sea,lw=1.9)
    ax.plot(x[::15],y[::15],'o',ms=3.2,mec=sea,mfc='white',mew=.85)
    ax.plot(1/3,k,'o',ms=5.8,mec='white',mfc=rust,zorder=3)
    ax.annotate('Bolza',xy=(1/3,k+.006),xytext=(1/3,.579),ha='center',
                arrowprops=dict(arrowstyle='->',lw=.85,color=ink),fontsize=8.6,weight='bold')
    ax.text(.012,k+.004,r'$\frac{3}{4}\log 2$',color=rust,va='bottom',fontsize=9)
    bx=ax.twinx()
    bx.spines['right'].set_visible(True)
    bx.set_ylabel(r'$10^3\,\varphi/(6\pi)$',color=muted,labelpad=2)
    bx.set_ylim(np.array(ax.get_ylim())*1000/(6*math.pi))
    bx.set_yticks([27,29,31,33])
    bx.tick_params(axis='y',colors=muted)
    save(fig,'phase','A real phase slice through Bolza')

def quotient():
    # Orthographic projection of the three orthogonal axes.
    rows=read('pairs')
    phi=.16
    tilt=.378
    c,s=np.cos(phi),np.sin(phi)
    x=np.array([c,s*np.sin(tilt)])
    y=np.array([-s,c*np.sin(tilt)])
    z=np.array([0,np.cos(tilt)])
    points={'0':z,'inf':-z,'1':x,'-1':-x,'i':y,'-i':-y}
    labels={'0':'0','inf':r'\infty','1':'1','-1':'-1','i':'i','-i':'-i'}
    fig,ax=plt.subplots(figsize=(3.5,1.95))
    fig.subplots_adjust(left=.01,right=.99,top=.99,bottom=.01)
    ax.set_aspect('equal')
    ax.set(xlim=(-1.32,3.55),ylim=(-1.27,1.27))
    ax.axis('off')
    colors={'adjacent':sea,'opposite':rust}
    for d in rows:
        p,q=points[d['a']],points[d['b']]
        if d['kind']=='adjacent':
            ax.plot(*zip(p,q),color='#a2bcc6',lw=.82,zorder=0)
    for d in rows:
        if int(d['paired']):
            p,q=points[d['a']],points[d['b']]
            ax.plot(*zip(p,q),color='white',lw=4.1,zorder=1)
            ax.plot(*zip(p,q),color=colors[d['kind']],lw=2.4,zorder=2)
            ax.scatter(*zip(p,q),s=30,ec='white',fc=colors[d['kind']],lw=.85,zorder=3)
    offsets={'0':(0,.21),'inf':(0,-.19),'1':(.22,.01),'-1':(-.23,0),
        'i':(-.29,-.332),'-i':(.33,.325)}
    for name,p in points.items():
        if name in ('i','-i'):
            ax.annotate('$'+labels[name]+'$',p,xytext=p+offsets[name],ha='center',va='center',fontsize=9,
                color=rust,arrowprops=dict(arrowstyle='-',lw=.7,color=rust,shrinkB=5,shrinkA=1))
        else:
            ax.text(*(p+offsets[name]),'$'+labels[name]+'$',ha='center',va='center',fontsize=9)
    ax.text(1.68,1.01,'Quotient fibers',fontsize=8.5,weight='bold',va='top')
    for d,u in enumerate((('adjacent',r'\{0,-1\}',r'\{\infty,1\}'),('opposite',r'\{i,-i\}'))):
        ypos=.52-d*.99
        kind=u[0]
        ax.plot([1.68,1.96],[ypos,ypos],c=colors[kind],lw=2.3)
        ax.text(2.08,ypos,kind,va='center',fontsize=8.2,color=colors[kind])
        for j,a in enumerate(u[1:]):
            ax.text(2.05,ypos-.34-.31*j,'$'+a+'$',va='center',fontsize=8.3)
    save(fig,'fibers','The elliptic pairing on the Weierstrass points')

def cover():
    fig,(ax,bx)=plt.subplots(2,1,figsize=(3.5,3.0),height_ratios=[1.2,1.])
    fig.subplots_adjust(left=.191,right=.968,top=.951,bottom=.15,hspace=.71)
    data=read('cover')
    x=np.arange(len(data))
    # Use a common palette for the three analytic tests in both panels.
    left=np.zeros(len(x))
    for key,title,color in [('reduction','Reduction',muted),('value','Value',sea),
                             ('taylor','Stationarity',rust),('phase','Phase',plum),
                             ('local','Local','#a79948')]:
        y=np.array([int(row[key])/1000 for row in data])
        ax.bar(x,y,width=1.,bottom=left,color=color,label=title)
        left+=y
    ax.set_xticks([0,12,24,36,48,60,72])
    ax.set_xlim(-.5,len(x)-.25)
    ax.set_ylim(0,102)
    ax.set_yticks([0,50,100])
    ax.set_ylabel('Leaves (k)',labelpad=2)
    ax.set_xlabel('Subdivision depth',labelpad=1)
    ax.text(.968,.955,'(a)',va='top',ha='right',transform=ax.transAxes,weight='bold')
    ax.legend(loc='upper right',bbox_to_anchor=(.989,.84),ncol=2,columnspacing=.72,
              fontsize=6.75,handlelength=1,handletextpad=.37,borderaxespad=0.2,labelspacing=.28)
    rows=read('rechecks')
    rule=[('1',sea,'o'),('2',rust,'s'),('3',plum,'^')]
    for k,color,m in rule:
        v=[d for d in rows if d['rule']==k]
        bx.scatter([int(d['order'])+.22*(int(k)-2) for d in v],[float(d['direct_gap_lo']) for d in v],
            c=color,marker=m,s=20,linewidth=.62,edgecolors='white',zorder=3)
    bx.set(yscale='log',xlim=(2.35,16.6),ylim=(1.4e-13,.00017))
    bx.set_yticks([1e-12,1e-9,1e-6])
    bx.set_xticks([3,5,7,9,11,13,16])
    bx.grid(axis='y',color=light,lw=.55)
    bx.set_ylabel('Test margin',labelpad=0)
    bx.set_xlabel(r'Last shell $N$',labelpad=1)
    bx.text(.968,.93,'(b)',va='top',ha='right',transform=bx.transAxes,weight='bold')
    save(fig,'covering','Exclusion by depth and high-precision rechecks')

if __name__=='__main__':
    profile()
    quotient()
    cover()
