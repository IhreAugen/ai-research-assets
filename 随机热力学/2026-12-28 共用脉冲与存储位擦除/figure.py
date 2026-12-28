"""All panels read the published numerical tables. Run after verify.py."""
import csv
from fractions import Fraction
import math
import os

os.environ["SOURCE_DATE_EPOCH"]="1798416000"
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mt
import numpy as np

ink="#173859"
sea="#006e73"
fire="#be4d28"
slate="#50687f"
light="#e2eaf0"
plt.rcParams.update({"font.family":"DejaVu Sans","mathtext.fontset":"dejavusans",
    "font.size":8.4,"axes.edgecolor":slate,"xtick.color":ink,"ytick.color":ink,
    "text.color":ink,"axes.labelcolor":ink,"axes.linewidth":.65,"xtick.major.width":.65,
    "ytick.major.width":.65,"xtick.major.size":2.5,"ytick.major.size":2.5,
    "legend.frameon":False,"legend.fontsize":7.5,"legend.handlelength":1.6,
    "legend.handletextpad":.45,"legend.borderaxespad":.2,"pdf.fonttype":42,
    "axes.spines.right":False,"axes.spines.top":False,"lines.linewidth":1.55})


def get(name):
    with open(name+'.csv',encoding='utf-8') as f:
        table=list(csv.DictReader(f))
    return {k: np.array([float(Fraction(r[k])) for r in table]) for k in table[0]}


def start(fig,ax,label,title):
    ax.set_axisbelow(True)
    ax.grid(axis="y",lw=.54,color=light)
    ax.text(0.,1.06,'('+label+')',weight='bold',ha='left',va='bottom',transform=ax.transAxes)
    ax.text(.116,1.06,title,weight='bold',fontsize=8.6,ha='left',va='bottom',transform=ax.transAxes)


def write(fig,stem):
    for fmt in ("pdf","png"):
        fig.savefig(stem+"."+fmt,dpi=300,facecolor="white",
                    metadata={"Creator":"Matplotlib"} if fmt=="pdf" else {"Software":"Matplotlib"})
    plt.close(fig)


def thermostat():
    fig,axes=plt.subplots(1,2,figsize=(7.05,2.53))
    fig.subplots_adjust(left=.082,right=.982,bottom=.196,top=.85,wspace=.32)
    for j,(key,title) in enumerate([("fast_trace","Fastest pulse"),("compact_trace","Smooth pulse")]):
        ax=axes[j];start(fig,ax,'ab'[j],title)
        t=get(key)
        ax.set_ylim(.072,.55)
        ax.set_xlim(0,t['t'][-1]*1.015)
        ax.axhline(.3,ls=(0,(3.5,2.4)),lw=.86,color=slate)
        ax.plot(t["t"],t["u"],color=slate,lw=1.1,label="Gate "+r"$u$")
        ax.plot(t["t"],t["p1"],color=sea,label=r"$p_1$",lw=1.8)
        ax.plot(t["t"],t["p2"],color=fire,label=r"$p_2$",lw=1.45,ls=(0,(3.3,1.5)))
        ax.set_yticks([.1,.2,.3,.4,.5])
        ax.set_xticks([0,2,4,6,8] if j==0 else [0,5,10,15,20])
        ax.plot(t['t'][-1],.3,'o',ms=3,color=ink,zorder=5)
        ax.set_xlabel("Time")
        if not j:
            ax.set_ylabel("Occupation probability")
        else:
            ax.legend(ncol=3,loc="lower center",columnspacing=1)
    write(fig,"pulses")


def size_effect():
    a=get('size_scan');b=get('kernel_scan')
    fig,axes=plt.subplots(1,2,figsize=(7.05,2.66))
    fig.subplots_adjust(left=.09,right=.978,bottom=.21,top=.854,wspace=.36)
    ax=axes[0];start(fig,ax,"a","Time per rate")
    ax.set_xscale('log',base=2)
    ax.plot(a["n"],a["D"]/a["n"],ls="--",color=slate,label=r"$D/n$",lw=1.2)
    ax.plot(a["n"],a["T"]/a["n"],'o-',color=sea,ms=3.3,label=r"$T_*/n$")
    ax.set_ylabel("Time / number of rates")
    ax.set_ylim(.62,1.6)
    ax.legend(loc="lower right")
    ax=axes[1];start(fig,ax,"b","Cost of exact matching")
    ax.set_xscale('log',base=2)
    ax.set_yscale('log')
    ax.plot(a['n'],a['mean_S_fast'],'o-',ms=3.1,color=fire,label="Fastest")
    ax.plot(b['n'],b['uniform'],'s--',ms=3,mfc="white",color=slate,lw=1.,label=r"Uniform, $+8L$")
    ax.plot(b['n'],b['mean_S'],'^-',ms=3.4,color=sea,label=r"Smooth, $+8L$")
    ax.set_ylabel(r"Mean excess heat  $\overline{\Sigma}$")
    ax.set_ylim(.0065,120)
    ax.set_yticks([.01,.1,1,10,100])
    ax.get_yaxis().set_major_formatter(mt.FuncFormatter(lambda x,p:f'{x:g}'))
    ax.legend(loc="center right",bbox_to_anchor=(1.,.40))
    for ax in axes:
        ax.set_xticks([2,4,8,16,32,64,128,256],labels=['2','4','8','16','32','64','128','256'])
        ax.set_xlim(1.8,310)
        ax.set_xlabel("Distinct rates  "+r"$n$")
    write(fig,'size_effect')


def band():
    e=get('equioscillation');b=get('band_scan')
    fig,axes=plt.subplots(1,2,figsize=(7.05,2.58))
    fig.subplots_adjust(left=.085,right=.975,bottom=.205,top=.844,wspace=.35)
    ax=axes[0];start(fig,ax,"a","Residual across the band")
    for y in (-1,1):
        ax.axhline(y,ls="--",color=slate,lw=.8)
    for n,col,ls in [(4,fire,'--'),(8,sea,'-')]:
        keep=e['n']==n
        ax.plot(e['r'][keep],e['normalized'][keep],color=col,ls=ls,lw=1.25,label=f"{n} stages")
    ax.set_xlim(1,2)
    ax.set_ylim(-1.16,1.57)
    ax.set_yticks([-1,-.5,0,.5,1])
    ax.legend(loc='upper center',ncol=2,columnspacing=1)
    ax.set_xlabel("Relaxation rate  "+r"$r$")
    ax.set_ylabel(r"Endpoint error / peak error")
    ax=axes[1];start(fig,ax,"b","Time at matched accuracy")
    x=b['log_inverse']
    ax.plot(x,x+math.log(.2),color=slate,lw=1.35,ls='--',label="Hold at target")
    ax.plot(x,b['T'],'o-',color=sea,ms=3.,label='Certified points')
    ax.plot(x,.5932076461648851*x,color=fire,ls=':',lw=1.5,label="Leading term")
    ax.set_xlim(0,40)
    ax.set_ylim(0,40)
    ax.legend(loc="upper left")
    ax.set_xlabel(r"Log inverse tolerance  $\log(1/\varepsilon)$")
    ax.set_ylabel("Time")
    write(fig,'band')


def certificate():
    a=get('heat_trace');q=get('heat_bounds')
    fig,axes=plt.subplots(1,2,figsize=(7.05,2.59))
    fig.subplots_adjust(left=.087,right=.979,bottom=.2,top=.848,wspace=.345)
    ax=axes[0];start(fig,ax,'a',r'Feasible pulse at $T=\log 8$')
    ax.axhline(.3,color=slate,ls=':',lw=1.)
    ax.step(a['t'],a['u'],where='post',color=slate,lw=1.15,label=r'Gate $u$')
    ax.plot(a['t'],a['p1'],color=sea,label=r'$p_1$')
    ax.plot(a['t'],a['p2'],color=fire,ls='--',label=r'$p_2$')
    ax.set_ylabel("Occupation probability")
    ax.set_ylim(.15,.56)
    ax.set_xlabel("Time")
    ax.set_xlim(0,math.log(8))
    ax.legend(loc="upper center",ncol=3,columnspacing=1.)
    ax=axes[1];start(fig,ax,"b","Minimum heat at five deadlines")
    x=np.log(q['m'])
    q0=math.log(9)*14/45
    ax.plot(math.log(4),q0,marker='D',ls='none',ms=4.,color=fire,label='Fastest pulse')
    ax.vlines(x,q['lower'],q['upper'],color=ink,lw=2.)
    ax.plot(x,(q['lower']+q['upper'])/2,'o',color=sea,ms=4.,label='Certified brackets')
    ax.axhline(math.log(2)+.3*math.log(.3)+.7*math.log(.7),color=slate,ls='--',lw=1.,label='Reversible heat')
    ax.set_ylim(.02,.75)
    ax.set_xlim(1.2,5.1)
    ax.set_ylabel(r"Heat to bath  $(k_{\rm B}T_{\rm bath})$")
    ax.set_xlabel("Time")
    ax.legend(loc="upper right")
    write(fig,'heat')


if __name__=='__main__':
    thermostat()
    size_effect()
    band()
    certificate()
