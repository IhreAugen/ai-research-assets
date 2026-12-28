"""Plot finite channels and continuum witnesses from the supplied data."""
from pathlib import Path
from fractions import Fraction
import csv
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.path import Path as Curve
from matplotlib.patches import PathPatch
from enclose import M, meshes, witnesses
import numpy as np

HERE = Path(__file__).resolve().parent
mpl.rcParams.update({
    "font.size": 8.4, "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": .65,
    "xtick.major.size": 3, "ytick.major.size": 3, "xtick.major.width": .6,
    "ytick.major.width": .6, "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
    "axes.labelpad": 2.2, "legend.fontsize": 7.7, "legend.frameon": False,
    "legend.borderaxespad": .25, "legend.handlelength": 1.5, "lines.linewidth": 1.25,
    "axes.titlelocation": "left", "axes.titlesize": 8.8, "axes.titlepad": 6,
    "axes.titleweight": "bold", "pdf.fonttype": 42, "savefig.facecolor": "white",
})
ink = "#1D3960"
sea = "#00766E"
coral = "#B84322"
grey = "#627586"
mist = "#EDF3F6"
textcolor = "#14273D"
mpl.rcParams.update({"text.color": textcolor, "axes.labelcolor": textcolor,
                     "axes.edgecolor": grey, "xtick.color": textcolor, "ytick.color": textcolor})


def save(fig, name):
    fig.savefig(HERE/(name+".pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(HERE/(name+".png"), dpi=240)
    plt.close(fig)


def data(name):
    with (HERE/name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def frame(a,title):
    a.set_title(title)
    a.yaxis.grid(True,color="#D8E2E8",lw=.55)
    a.set_axisbelow(True)


def bypass():
    fig,(left,a) = plt.subplots(1,2,figsize=(6.85,2.34),gridspec_kw={"width_ratios":[1.08,1]})
    fig.subplots_adjust(left=.023,right=.975,top=.854,bottom=.202,wspace=.31)
    left.set_title("(a)  Reroute a fraction of unit current")
    left.set_axis_off()
    left.set_xlim(-.38,3.4)
    left.set_ylim(-1.28,1.76)
    path = Curve([(0,0),(.06,1.57),(1.94,1.57),(2,0)],
                 [Curve.MOVETO,Curve.CURVE4,Curve.CURVE4,Curve.CURVE4])
    left.add_patch(PathPatch(path,fc="none",ec=coral,lw=1.6))
    left.plot([0,3],[0,0],color=ink,lw=1.6)
    for i,name in enumerate(["0","1/3","2/3","1"]):
        pin = i in (0,3)
        left.plot(i,0,"s" if pin else "o",ms=7.7,mew=1.4,color=ink,mfc=ink if pin else "white")
        left.text(i,-.23,"$"+name+"$",ha="center",va="top",fontsize=8.1)
        if i != 3:
            left.text(i+.5,.14,r"$3(1-t)$" if i<2 else r"$3$",fontsize=7.9,
                      color=ink,ha="center",va="bottom")
    left.text(1,1.29,r"$3t/2$",ha="center",va="bottom",color=coral)
    left.text(3.31,1.03,"edge rates",ha="right",fontsize=7.7,color=grey)
    left.text(1.48,-.96,r"fixed densities $h$ and fixed $G=1$",color=sea,ha="center")
    frame(a,"(b)  The bypass increases noise")
    d = data("bypass.csv")
    t = np.linspace(0,1,301)
    a.plot(t, 4/9+t/(3*(4-t)),color=coral,lw=1.6)
    a.plot([float(Fraction(r["fraction"])) for r in d],[float(Fraction(r["F"])) for r in d],
           "o",color=ink,mfc="white",ms=4.2,mew=1)
    a.plot(1,5/9,"o",ms=4.5,mec=coral,mfc="white",mew=1.1)
    a.annotate(r"$t=1/2$",xy=(.5,31/63),xytext=(.26,.518),ha="center",color=ink,
               arrowprops=dict(arrowstyle="-",color=ink,lw=.8,shrinkB=4))
    a.set(xlim=(-.035,1.03),ylim=(.436,.562),xlabel=r"bypass fraction $t$",ylabel=r"$F$")
    a.set_xticks([0,.25,.5,.75,1],labels=[0,"0.25","0.5","0.75",1])
    a.set_yticks([4/9,31/63,5/9],labels=[r"$4/9$",r"$31/63$",r"$5/9$"])
    save(fig,"bypass")


def profiles():
    table = data("attainable.csv")
    drops = data("resistances.csv")
    fig,(a,b,c) = plt.subplots(1,3,figsize=(7.02,2.42),gridspec_kw={"width_ratios":[1,1.15,.95]})
    fig.subplots_adjust(left=.069,right=.987,bottom=.203,top=.858,wspace=.49)
    frame(a,"(a)  Edge resistances")
    for n,color,marker in [(5,ink,"s"),(16,sea,"o"),(64,coral,"^")]:
        row = [v for v in drops if int(v["n"])==n and v["method"]=="fit"]
        xx = np.arange(n+1)/n
        yy = [(n+1)*int(v["drop"])/int(v["denominator"]) for v in row]
        a.plot(xx,yy,color=color,marker=marker,ms=3.2,mew=.9,mfc="white",
               markevery=[0,n] if n==64 else 1,label=rf"$n={n}$",lw=1.15)
    a.set(xlabel=r"edge index $i/n$",ylabel=r"$(n+1)r_i$",ylim=(.53,3.42),xlim=(-.05,1.05))
    a.set_xticks([0,.5,1],labels=[0,"0.5",1])
    a.set_yticks([1,2,3])
    a.legend(loc="upper center",labelspacing=.23)
    frame(b,"(b)  Finite designs")
    n = np.array([int(v["n"]) for v in table if v["method"]=="fit"])
    fit = np.array([float(Fraction(v["n_excess_upper"])) for v in table if v["method"]=="fit"])
    b.plot(n,n/(3*(n+1)),color=grey,ls="--",lw=1.3,label="uniform")
    b.axhline(.30375975,ls=":",lw=1.3,color=coral)
    b.plot(n,fit,marker="o",ms=3.2,mfc="white",color=ink,mew=1,lw=1.2,label="upper bound")
    b.plot(n[:4],fit[:4],"o",color=ink,ms=3.1)
    b.set_xscale("log",base=2)
    b.set(xlabel=r"sites $n$",ylabel=r"$n(F-1/3)$",xlim=(1.74,146),ylim=(.2,.342))
    b.set_xticks([2,8,32,128],labels=[2,8,32,128])
    b.set_yticks([.21,.25,.29,.33])
    b.legend(loc="lower right",labelspacing=.35)
    b.text(1.99,.3065,r"limit $\alpha$",color=coral,va="bottom",fontsize=7.7)
    frame(c,"(c)  Density in voltage")
    _,z = meshes(M)
    _,_,profile = witnesses()
    x = np.array(z)/z[-1]
    rho = np.array([float(p) for p in profile])/np.diff(x)
    c.stairs(rho,x,baseline=None,color=sea,lw=1.35)
    c.axhline(1,ls="--",lw=1,color=grey)
    c.text(.5,.55,"trial density",ha="center",color=sea,fontsize=7.6)
    c.set(xlabel=r"voltage $t$",ylabel=r"$\rho(t)$",ylim=(0,1.52),xlim=(-.02,1.02))
    c.set_xticks([0,.5,1],labels=[0,"0.5",1])
    c.set_yticks([0,.5,1,1.5],labels=[0,"0.5",1,"1.5"])
    save(fig,"profiles")


if __name__ == "__main__":
    bypass()
    profiles()
