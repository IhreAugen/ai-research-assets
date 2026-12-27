"""Build plots solely from projection.csv and variance.csv."""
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
