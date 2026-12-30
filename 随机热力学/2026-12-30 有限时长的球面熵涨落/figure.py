"""Figures for finite spherical entropy tails. All quantitative curves use saved tables."""
import csv
from pathlib import Path
import math
import numpy as np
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

def midpoint(row):
    return (float(row["lo"])+float(row["hi"]))/2

def witness():
    fig,(ax,bx)=paper(h=2.55)
    fig.subplots_adjust(left=.083,bottom=.21,wspace=.33)
    for ax0,prefix,x,color,tag,txt in (
        (ax,"",[.03,(.7-math.sqrt(.056))**2,.3844],rust,"a","Original test A"),
        (bx,"early_",[.18,.29,.39],sea,"b","Second test B")):
        data=[r for r in read(prefix+"tails") if r["tau"]=="120" and r["curve"]=="entropy"]
        assert len(data)==3
        z=np.array([midpoint(row) for row in data])
        l,m,r=x
        base=z[0]+(np.array(x)-l)*(z[2]-z[0])/(r-l)
        diff=(z[1]-base[1])*1000
        gap=next(row for row in read(prefix+"chords") if row["tau"]=="120" and row["curve"]=="entropy")
        assert abs(diff/1000-midpoint(gap))<2e-15
        # Identical affine change of ordinates in both panels, preserving gaps.
        z=1000*(z+.25*np.array(x)-.18)
        base=1000*(base+.25*np.array(x)-.18)
        ax0.plot(x,base,color=muted,lw=1.2)
        ax0.vlines(m,z[1],base[1],color=color,lw=1.8)
        ax0.scatter(m,base[1],s=19,color="white",edgecolors=muted,lw=1,zorder=4)
        ax0.scatter(x,z,s=28,color=color,edgecolors="white",lw=.75,zorder=5)
        ax0.set_xticks(x,[f"{l:.2f}",r"$y_*$" if tag=="a" else "0.29","0.3844" if tag=="a" else f"{r:.2f}"])
        ax0.set_xlabel("Entropy fraction  $y$",labelpad=2)
        ax0.set_xlim(l-.08*(r-l),r+.106*(r-l))
        head(ax0,tag,txt)
        ax0.text(m+(-.034 if tag=="a" else .029)*(r-l),(z[1]+base[1])/2,f"{diff:+.4f}".replace("-","\u2212"),
                 color=color,weight='bold',ha="right" if tag=="a" else "left",va="center",fontsize=8.7)
    ax.set_ylabel(r"$10^3\,[D_{120}(y)+y/4-0.18]$",labelpad=2)
    ax.set_ylim(.38,6.92);ax.set_yticks([1,2,3,4,5,6])
    bx.set_ylim(.78,1.72);bx.set_yticks([.8,1,1.2,1.4,1.6])
    save(fig,'witness','At one finite time two chords give opposite signs')

def periods():
    fig,(a,b)=paper(h=2.60)
    fig.subplots_adjust(left=.088,right=.965,bottom=.21,wspace=.39)
    rows=read('chords')
    head(a,'a','Nine finite horizons')
    a.axhline(0,lw=1,c=muted)
    a.set_xlabel(r"Scale  $\tau$",labelpad=2)
    a.set_ylabel(r"$10^3$ chord excess",labelpad=2)
    for k,name,col,marker in [(0,'entropy',sea,'o'),(1,'activity',plum,'s')]:
        r=[r for r in rows if r['curve']==name and '.' not in r['tau']]
        x=np.array([int(q['tau']) for q in r])
        y=np.array([midpoint(q)*1000 for q in r])
        e=[(float(q['hi'])-float(q['lo']))*500 for q in r]
        a.errorbar(x+(k-.5)*12,y,yerr=e,marker=marker,markersize=3.8 if k==0 else 3.1,
                   color=col,capsize=2,elinewidth=.9,ls='none',label=name.capitalize())
    a.set_xlim(88,635);a.set_ylim(-3.3,12.8);a.set_yticks([-2,0,3,6,9,12])
    a.set_xticks([120,240,360,480,600])
    a.legend(loc="upper left",borderpad=.02,handlelength=1.2,handletextpad=.4)
    head(b,'b','Opposite signs $10^{-6}$ apart')
    sel=[r for r in rows if r['curve']=='entropy' and r['tau'].startswith('150.048')]
    b.axhline(0,color=muted,lw=1)
    for j,r in enumerate(sel):
        vals=np.array([float(r['lo']),float(r['hi'])])*1e12
        c=rust if j==0 else sea
        b.vlines(j,*vals,color=c,lw=3)
        b.hlines(vals,j-.08,j+.08,color=c,lw=1.3)
        b.text(j,vals.mean()+(-13 if j==0 else 13),'Negative' if j==0 else 'Positive',
               ha='center',va='center',color=c,fontsize=8.5,weight='bold')
    b.set_xlim(-.36,1.36);b.set_ylim(-54,59)
    b.set_xticks([0,1],[r['tau'] for r in sel])
    b.set_yticks([-40,-20,0,20,40])
    b.set_xlabel(r"Scale  $\tau$",labelpad=2)
    b.set_ylabel(r"$10^{12}$ entropy excess",labelpad=2)
    save(fig,'periods','Original chord test at the nine horizons and near a zero')

def errors():
    fig,(a,b)=paper(h=2.52)
    fig.subplots_adjust(left=.099,right=.975,bottom=.21,wspace=.42)
    rows=read('comparison')
    head(a,'a','Discrepancy at 16 radii')
    head(b,'b','Fraction of the grid shift')
    a.set_ylabel(r"$10^6\,(D_\tau-d_{16})$",labelpad=2)
    b.set_ylabel("Absolute ratio",labelpad=2)
    for pt,c,m,label in [('left',sea,'o',r'$0.03$'),('middle',plum,'s',r'$y_*$'),
                         ('right',rust,'^',r'$0.3844$')]:
        r=[k for k in rows if k['point']==pt]
        x=np.array([int(k['tau']) for k in r])
        for ax,key,scale in [(a,'reported_minus_smooth',-1e6),(b,'abs_ratio',1)]:
            y=np.array([[float(k[key+'_'+j])*scale for j in ['lo','hi']] for k in r])
            ax.errorbar(x,y.mean(axis=1),yerr=np.ptp(y,axis=1)/2,marker=m,markersize=4,
                        color=c,capsize=1.5,elinewidth=1,ls='none',label=label)
    a.legend(title="Threshold",title_fontsize=8.2,loc='upper right',handletextpad=.35,
             borderpad=.02,handlelength=1)
    a.set_ylim(.09,3.45)
    b.set_ylim(.5260,.5329);b.set_yticks([.527,.529,.531])
    for ax in (a,b):
        ax.set_xticks([120,240,360,480,600]);ax.set_xlim(88,633)
        ax.set_xlabel(r"Scale  $\tau$",labelpad=2)
    save(fig,'errors','Continuous probabilities versus prior finite-shell estimates')

if __name__=="__main__":
    witness()
    periods()
    errors()
