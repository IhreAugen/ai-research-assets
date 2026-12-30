"""Figures for the finite observation problem. All quantitative curves use saved tables."""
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
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.2,'axes.labelsize':9,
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


def xy(data,name):
    return np.array([float(a[name]) for a in data])
def profile():
    fig,ax=plt.subplots(figsize=(3.40,2.36))
    fig.subplots_adjust(left=.18,bottom=.20,right=.96,top=.93)
    for i in range(2):
        data=[r for r in read("profiles") if r["ray"]==str(i)]
        x=xy(data,"degrees")
        for col,c in [("short_normalized",sea),("long_normalized",rust)]:
            y=xy(data,col)
            ax.plot(x,y,color=c,ls="-" if i else (0,(3,2)),lw=1.45)
            ax.plot(x[-1],y[-1],marker="s" if i else "o",ms=3.8,
                    color=c,mfc=c if i else "white")
    ax.set(ylim=(-.68,1.13),xlim=(-.7,56.5),xticks=[0,10,20,30,40,50],
           yticks=[-.5,0,.5,1],xlabel="Angle from a branch point (degrees)",
           ylabel="Relative area correction")
    ax.axhline(0,color=muted,lw=.7,zorder=0)
    ax.annotate("Short",xy=(9,.56),xytext=(15,.88),color=sea,
            arrowprops=dict(color=sea,arrowstyle="-",lw=.85))
    ax.annotate("Long",xy=(12,.39),xytext=(2,-.19),color=rust,
            arrowprops=dict(color=rust,arrowstyle="-",lw=.85))
    ax.legend(handles=[Line2D([],[],color=ink,ls=(0,(3,2)),lw=1.2,label="To edge"),
                    Line2D([],[],color=ink,lw=1.2,label="To face")],
              handletextpad=.5,handlelength=1.6,labelspacing=.15,loc="upper right",borderaxespad=0)
    save(fig,"profile","Canonical clock corrections along two spherical rays")

def branch():
    data=[r for r in read("heat") if (r["extra"],r["L"])==("3","63")]
    fig,ax=plt.subplots(figsize=(3.4,2.26))
    fig.subplots_adjust(left=.175,bottom=.21,right=.963,top=.947)
    x=xy(data,"T")
    ax.fill_between(x,xy(data,"lo"),xy(data,"hi"),color="#b6dfdc",lw=0)
    ax.semilogx(x,xy(data,"hi"),c=sea,lw=.92)
    ax.semilogx(x,xy(data,"lo"),c=sea,lw=.92)
    ax.semilogx(x,xy(data,"adjusted"),c=ink,lw=1.45)
    ax.set(xlim=(.0035,1.23),ylim=(-.045,1.07),ylabel="Fraction of long-time limit",
           yticks=[0,.25,.5,.75,1],xlabel=r"Observation time $T$")
    ax.set_xticks([.005,.01,.03,.1,.3,1],[".005",".01",".03",".1",".3","1"])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.annotate("Analytic bounds",xy=(.052,.44),xytext=(.005,.74),color=sea,
            arrowprops=dict(color=sea,arrowstyle="-",lw=.85))
    ax.annotate("Spectral\nestimate",xy=(.08,.50),xytext=(.24,.072),color=ink,
            arrowprops=dict(color=ink,arrowstyle="-",lw=.85))
    save(fig,"signal","Scaled branch response and continuum bounds")

def errors():
    data=read("modes")
    fig,ax=plt.subplots(figsize=(3.4,2.26))
    fig.subplots_adjust(left=.192,bottom=.209,right=.953,top=.943)
    for k,c,name in [(0,ink,"None"),(1,sea,"One"),(2,plum,"Two"),(3,rust,"Three")]:
        a=[r for r in data if int(r["extra"])==k]
        x=xy(a,"L")
        y=np.abs(xy(a,"edge_missed"))
        ax.semilogy(x,y,color=c,lw=1.32,label=name,marker=["o","D","^","s"][k],
            ms=3.9,mfc="white" if k in (0,2) else c,mew=.95,
            ls=(0,(3,2)) if k==2 else "-")
    ax.grid(axis="y",color=light,lw=.6)
    ax.set(xlim=(5,65),ylim=(1.e-11,.0037),xticks=x,
          yticks=[10.**(-k) for k in [3,5,7,9,11]],
          xlabel=r"Highest harmonic degree $L$",ylabel="Absolute error at the pole")
    ax.legend(loc="lower left",handletextpad=.45,ncol=1,handlelength=1.7,
              labelspacing=.08,borderpad=.15)
    save(fig,"basis","Effect of adding one, two or three branch functions")

def models():
    fig,axs=plt.subplots(1,2,figsize=(6.4,2.3))
    fig.subplots_adjust(left=.108,bottom=.225,right=.966,top=.87,wspace=.35)
    for j,(side,lab) in enumerate([("short","Small times"),("long","Large times")]):
        ax=axs[j]
        for n,c,m in [(5,ink,"o"),(7,rust,"s"),(9,sea,"^")]:
            a=[r for r in read("response") if int(r["n"])==n and r["side"]==side]
            x=xy(a,"T")
            y=xy(a,"ratio")
            ax.semilogx(x,y,color=c,marker=m,ms=3.4,lw=1.15,label=str(n)+" sites")
        ax.axhline(1,color=muted,lw=.6,ls="--")
        ax.set_title(lab,fontsize=9.2)
        ax.set_xlabel(r"Observation time $T$")
        ax.set_ylim([0,1.15] if j==0 else [0,1.42])
        if j==0:ax.set_ylabel("Gain / asymptotic gain")
        else:ax.legend(loc="lower right",labelspacing=.25)
    save(fig,"networks","Stationary clock trials on finite networks")

if __name__=="__main__":
    profile()
    branch()
    errors()
    models()
