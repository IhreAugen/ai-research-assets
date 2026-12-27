"""Build the two figures from projection.csv, variance.csv and lag.csv."""
import csv
from pathlib import Path
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt

BASE=Path(__file__).resolve().parent
ink,teal,red,gray = "#16364b","#006e68","#b24a26","#526977"
mpl.rcParams.update({"font.size":9,"text.color":ink,"axes.labelcolor":ink,
    "axes.spines.top":False,"axes.spines.right":False,"axes.edgecolor":"#abbdc6",
    "xtick.color":gray,"ytick.color":gray,"axes.titleweight":"bold",
    "font.family":"DejaVu Sans","axes.titlepad":10,"pdf.fonttype":42})


def read(name):
    with (BASE/name).open(encoding="utf8") as f:
        return list(csv.DictReader(f))


rows=read("projection.csv")
var=read("variance.csv")
fig=plt.figure(figsize=(9.4,3.2),layout="constrained")
gs=fig.add_gridspec(1,3,width_ratios=[1,1,1.12],wspace=.06)
for j in range(2):
    ax=fig.add_subplot(gs[j])
    ax.set_title(["a   Even frequencies","b   Odd frequencies"][j],loc="left",fontsize=10)
    for s,label,color,marker in [(0.,r"$0$ (limit)",gray,"o"),(.23,r"$0.23$",teal,"s"),
                                 (.5j,r"$i/2$",red,"^")]:
        r=[z for z in rows if int(z['n'])%2==j and complex(z['s'])==s]
        n=np.array([float(z['n']) for z in r])
        y=np.array([float(z['modulus']) for z in r])
        lim=float(r[-1]["limit_modulus"])
        ax.axhline(lim,lw=1.15,ls="--",color=color,alpha=.7)
        ax.plot(n,y,marker=marker,linestyle="none",ms=4.1,mfc="white",color=color,label=label)
    ax.grid(axis="x",alpha=.18)
    ax.set_xscale("log",base=2)
    ax.set_xlim(.8,170)
    ax.set_ylim(-.024,.55)
    ax.set_xticks([1,4,16,64],["1","4","16","64"])
    ax.set_xlabel("Frequency  $n$")
    if j==0:
        ax.set_ylabel(r"Projection size  $|n B_n|$")
        ax.legend(loc="center right",title="Offset  $s$",ncol=1,fontsize=8,title_fontsize=8,
                  frameon=False,handlelength=1.,borderaxespad=.45,bbox_to_anchor=(1,.335))
    else:
        ax.text(4.4,.462,"Dashed lines give\nstationary-phase limits",fontsize=8,color=gray)

ax=fig.add_subplot(gs[2])
t=np.array([float(x["t"]) for x in var])
R=np.array([float(x["ratio"]) for x in var])
exact=np.array([float(x["exact"]) for x in var])
ax.set_title("c   A quadratic response",loc="left",fontsize=10)
ax.set_xlabel("Potential amplitude  $t$")
ax.set_ylabel("Excess variance ratio")
inds=t>0
ax.set_xscale("log")
ax.set_yscale("log")
ax.plot(t[inds],exact[inds]-1,color=teal,label=r"$I_0(t)^2-1$",lw=1.75)
ax.plot(t[inds][::3],R[inds][::3]-1,color=teal,marker="o",mfc="white",ms=4,ls="none",
        label="Fourier solve")
ax.plot(t[inds],.5*t[inds]**2,color=red,ls="--",label=r"$t^2/2$",lw=1.25)
ax.set_xlim(.0007,3.4)
ax.set_ylim(1.2e-7,30)
ax.set_yticks([1e-6,.0001,.01,1])
ax.grid(alpha=.2)
ax.legend(frameon=False,fontsize=8,loc="upper left")
fig.savefig(BASE/"winding.pdf",bbox_inches="tight",metadata={"CreationDate":None,"ModDate":None})
fig.savefig(BASE/"winding.png",dpi=190,bbox_inches="tight")
plt.close(fig)

# Transition rates and adjacent-block covariances, computed without path sampling.
lag=read("lag.csv")
fig,(left,right)=plt.subplots(1,2,figsize=(8.9,3.05),layout="constrained")
for ax,title,ylabel in [
    (left,"a   Finite-block variance",r"$\mathbb{E}[Y_0^2]/(2T)$"),
    (right,"b   Reversal at the shared endpoint",r"$-\mathbb{E}[Y_0Y_1]$")]:
    ax.set_title(title,loc="left",fontsize=10)
    ax.set_xlabel(r"Block length  $T$")
    ax.set_ylabel(ylabel)
    ax.set_xscale("log")
    ax.set_xticks([.02,.2,1,5],["0.02","0.2","1","5"])
    ax.set_xlim(.0145,7.)
    ax.grid(alpha=.18)
left.set_ylim(.04,1.06)
right.set_yscale("log")
right.set_ylim(1e-5,3.5)
for a,col,mark in [(.4,teal,"o"),(1,ink,"s"),(2,red,"^")]:
    sub=[v for v in lag if float(v["amplitude"])==a]
    T=np.array([float(v["T"]) for v in sub])
    opts=dict(color=col,marker=mark,ms=4.4,mfc="white",lw=1.45)
    left.axhline(float(sub[0]["asymptotic"]),ls="--",color=col,lw=.95,alpha=.82)
    left.plot(T,[float(v["finite_half_rate"]) for v in sub],**opts)
    right.plot(T,[float(v["negative_adjacent"]) for v in sub],label=f"$a={a}$",**opts)
left.text(.018,.43,"Dashed lines show\nlong-time values",color=gray,fontsize=8)
right.legend(frameon=False,loc="upper left",fontsize=8.5)
fig.savefig(BASE/"blocks.pdf",bbox_inches="tight",metadata={"CreationDate":None,"ModDate":None})
fig.savefig(BASE/"blocks.png",dpi=175,bbox_inches="tight")
