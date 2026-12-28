"""Draw only the numerical data saved by verify.py."""
from pathlib import Path
import csv

import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

BASE = Path(__file__).resolve().parent
ink,teal,sand,orange,muted = "#193949","#006f69","#f4ede4","#ba4d28","#536c77"
mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"text.color":ink,
                     "axes.labelcolor":ink,"axes.spines.top":False,"axes.spines.right":False,
                     "axes.edgecolor":"#adbdc0","xtick.color":muted,"ytick.color":muted,
                     "axes.titleweight":"bold","pdf.fonttype":42,"axes.titlepad":11})


def read(name):
    with (BASE/name).open(encoding="utf8") as src:
        return list(csv.DictReader(src))


p = read("pumps.csv")
data = {k:np.array([float(row[k]) for row in p]) for k in p[0]}
edges = [r for r in read("strokes.csv") if float(r["J"])==.0001]
jj = data["J"]

fig = plt.figure(figsize=(9.4,3.3),layout="constrained")
gs = fig.add_gridspec(1,3,width_ratios=[1.05,1.07,1.55],wspace=.08)
ax = fig.add_subplot(gs[0])
ax.set_title("a   Three successive gates",loc="left",fontsize=10)
ax.set_xlim(-1.21,1.16)
ax.set_ylim(-1.25,1.47)
ax.set_aspect("equal")
ax.axis("off")
points = [(-.83,-.58),(0,.83),(.83,-.58)]
for e,(i,j) in enumerate([(0,1),(1,2),(2,0)]):
    ai,aj=np.array(points[i]),np.array(points[j])
    arrow = FancyArrowPatch(ai,aj,shrinkA=13,shrinkB=13,mutation_scale=15,
                            arrowstyle="-|>",lw=2,color=teal)
    ax.add_patch(arrow)
    loc = .5*(ai+aj)+np.array([(-.25,.13),(.25,.13),(0,-.25)][e])
    ax.text(*loc,["1","2","3"][e],fontsize=10,ha="center",va="center",color=teal,
            weight="bold",bbox=dict(boxstyle="circle,pad=.2",fc="#e1f3ef",ec="none"))
for pos,state in zip(points,"ABC"):
    ax.text(*pos,state,ha="center",va="center",color="white",weight="bold",
            bbox=dict(boxstyle="circle,pad=.45",fc=ink,ec="none"))
ax.text(0,-.085,"$J$",ha="center",va="center",fontsize=16)
ax.text(0,-1.23,"Both directions open per gate",ha="center",fontsize=8,color=muted)

ax = fig.add_subplot(gs[1])
ax.set_title("b   Counts per unit current",loc="left",fontsize=10)
idx = next(i for i,x in enumerate(jj) if x==1e-4)
acts = np.array([float(r["activity"]) for r in edges])/jj[idx]
eq = data["B"][idx]/(3*jj[idx])
ax.axhline(eq,color=orange,linestyle="--",lw=1.6)
ax.bar([1,2,3],acts,color=teal,width=.56,zorder=3)
for i,y in enumerate(acts):
    ax.text(i+1,y-.14,f"{y:.2f}",ha="center",va="top",color="white",weight="bold")
ax.set_xticks([1,2,3],["1","2","3"])
ax.set_xlabel("Gate")
ax.set_yticks([0,1,2,3])
ax.set_ylim(0,3.65)
ax.set_xlim(.45,3.55)
ax.text(.55,3.39,"Equal-ratio level",color=orange,fontsize=8)
ax.text(.55,3.13,r"$J=10^{-4}$",fontsize=8)
ax.grid(axis="y",alpha=.2)

ax = fig.add_subplot(gs[2])
ax.set_title("c   Extra entropy forced by the kernel",fontsize=10,loc="left")
ax.set_xscale("log")
ax.axvspan(jj[0],1e-4,color="#e1f3ef")
ax.plot(jj,data["gap_by_J"],color=teal,lw=2)
ax.plot(jj,np.maximum(0,data["lower_gap_by_J"]),color=orange,lw=1.85,ls="--")
ax.set_xlim(jj[0],jj[-1])
ax.set_ylim(-.04,.80)
ax.set_xlabel("Pumped current  $J$")
ax.set_ylabel(r"$(\Sigma-\Sigma_0)/J$")
ax.text(1.55e-6,.49,"Exact\nminimum",color=teal,va="top",fontsize=8.6)
ax.text(1.9e-4,.69,"Three-gate value",color=teal,fontsize=8.4)
ax.text(.000018,.13,"Interval bound",color=orange,fontsize=8.4)
ax.set_yticks([0,.2,.4,.6,.8])
ax.grid(axis="y",alpha=.2)
fig.savefig(BASE/"gates.pdf",metadata={"CreationDate":None,"ModDate":None},bbox_inches="tight")
fig.savefig(BASE/"gates.png",dpi=190,bbox_inches="tight")
