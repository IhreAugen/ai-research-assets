"""Render publication figures only from the tables shipped with the paper."""
import csv
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import ScalarFormatter
import numpy as np

HERE = Path(__file__).resolve().parent
blue = "#193E66"
red = "#AA3B1A"
sea = "#007068"
gray = "#597081"
pale = "#E8EEF2"
ink = "#172E44"
mpl.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8.4,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.linewidth": .65, "axes.titleweight": "bold",
                     "axes.titlesize": 8.6, "axes.titlelocation": "left",
                     "axes.titlepad": 7., "axes.labelpad": 2.,
                     "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
                     "xtick.major.size": 3., "ytick.major.size": 3.,
                     "legend.fontsize": 7.6, "legend.frameon": False,
                     "text.color": ink, "axes.labelcolor": ink, "axes.edgecolor": gray,
                     "xtick.color": ink, "ytick.color": ink, "legend.handlelength": 1.5,
                     "pdf.fonttype": 42, "lines.linewidth": 1.35,
                     "mathtext.fontset": "dejavusans"})


def rows(file):
    with (HERE/(file+".csv")).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def dump(fig, name):
    fig.savefig(HERE/(name+".pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(HERE/(name+".png"), dpi=240)
    plt.close(fig)

from matplotlib.patches import FancyArrowPatch
from matplotlib.ticker import LogLocator, NullFormatter


def data(name, cols):
    r = rows(name)
    return [np.array([float(s[k]) for s in r]) for k in cols.split()]


def schematic():
    f = plt.figure(figsize=(3.42, 3.27))
    ax = f.add_axes([.035, .58, .94, .39])
    ax.set(xlim=(-.44, 2.44), ylim=(-.43, .98))
    ax.axis("off")
    ax.text(-.42, .96, "(a)  Net output in three windows", fontweight="bold", va="top")
    for s, t, y, c, val in [(0, 2, .20, sea, r"$W$"), (0, 1, .08, blue, "0.35"),
                            (1, 2, .08, blue, "0.38")]:
        rad = -.31 if t-s == 1 else -.34
        a = FancyArrowPatch((s, y), (t, y), connectionstyle="arc3,rad="+str(rad),
                            arrowstyle="-", lw=1.6, color=c, transform=ax.transData)
        ax.add_patch(a)
        ax.text((s+t)/2, y+(.23 if t-s == 1 else .48), val, color=c,
                va="center", ha="center", bbox={"facecolor":"white", "edgecolor":"none", "pad":.6})
    for j, name in enumerate(("Early", "Focal", "Late")):
        ax.text(j, .04, name, ha="center", va="center", color="white", fontweight="bold",
                bbox=dict(facecolor=red if j == 1 else blue, edgecolor="none",
                          boxstyle="round,pad=.34"))
    ax.text(1, -.31, r"$\mathrm{Var}=0.90$     $\langle\mathrm{jumps}\rangle=2$",
            va="center", ha="center", color=red)
    ax = f.add_axes([.175, .138, .77, .351])
    w, low = data("threshold", "W lower")
    ax.plot(w[1:], low[1:], color=blue)
    ax.axhline(low[0], color=gray, ls=":", lw=.95)
    ax.text(1.e-15, .341, r"Exact zero     $0.3222$", va="center", color=gray, size=7.6)
    ax.set_xscale("log")
    ax.set_xlim(1.e-16, .6)
    ax.set_ylim(-.015, .39)
    ax.set_xticks([1.e-16, 1.e-12, 1.e-8, 1.e-4, 1])
    ax.axvline(.01851038541209, color=sea, lw=.9, ls="--")
    ax.annotate("0.01851", xy=(.01851, .014), xytext=(2.e-9, .065), color=sea, fontsize=7.5,
                arrowprops=dict(arrowstyle="->", color=sea, lw=.8))
    ax.set_xlabel(r"Upper bound on $W$")
    ax.set_ylabel(r"Lower bound on $\Sigma$")
    ax.set_title("(b)  Allowing a small correlation")
    dump(f, "windows")


def optimum():
    f, ax = plt.subplots(1, 2, figsize=(6.98, 2.22))
    f.subplots_adjust(left=.085, right=.985, bottom=.21, top=.84, wspace=.34)
    a = ax[0]
    n, val, floor = data("split", "sites Sigma minimum")
    a.plot(n, val, "o-", ms=3.9, color=blue)
    a.axhline(floor[0], ls="--", color=red, lw=1.05)
    a.annotate("Infimum  0.322204", xy=(17000, floor[0]), xytext=(3300, .425), color=red, fontsize=7.4, arrowprops=dict(arrowstyle="->", color=red, lw=.75))
    a.set_xscale("log", base=2)
    a.set_xticks([256, 1024, 4096, 16384, 65536],
                 [r"$2^{8}$", r"$2^{10}$", r"$2^{12}$", r"$2^{14}$", r"$2^{16}$"])
    a.set_ylim(.301, .565)
    a.set_xlabel("Sites in the construction")
    a.set_ylabel(r"Entropy production $\Sigma$")
    a.set_title(r"(a)  Fixed jump count, $W=0$")
    a = ax[1]
    R, y, base = data("slow", "R Sigma lower")
    a.loglog(R, y, "o-", color=sea, ms=3.6, label="Slow protocol")
    a.loglog(R, base, "--", color=red, label="Row bound")
    a.set_xlabel("Mean jumps in focal window")
    a.set_ylabel(r"Entropy production $\Sigma$")
    a.set_title("(b)  Fixed full covariance, free jumps")
    a.legend(loc="upper right", handletextpad=.45, borderaxespad=.15)
    a.set_xlim(30, 2.e5)
    a.set_ylim(3.e-6, .2)
    a.yaxis.set_major_locator(LogLocator(numticks=6))
    a.yaxis.set_minor_locator(LogLocator(subs=[.2,.4,.6,.8],numticks=10))
    a.yaxis.set_minor_formatter(NullFormatter())
    dump(f, "cost")


def finite_size():
    f = plt.figure(figsize=(3.42, 2.45))
    a = f.add_axes([.182, .19, .765, .715])
    d, n, low, asym = data("capacity", "delta sites lower asymptote")
    a.fill_between(d, low*d, n*d, color=pale)
    a.plot(d, n*d, "o-", ms=2.9, color=blue, lw=.8, label="Construction")
    a.plot(d, asym*d, "--", color=red, lw=1.25, label="Sharp limit")
    a.plot(d, low*d, color=sea, lw=1.05, label="Finite lower bound")
    a.set_xscale("log")
    a.set_ylim(0., .0082)
    a.set_xlim(1.8e-10, .0011)
    a.set_xticks([1.e-9, 1.e-7, 1.e-5, 1.e-3])
    a.set_xlabel(r"Distance from equilibrium threshold  $\delta$")
    a.set_ylabel(r"Sites times distance  $n\delta$")
    a.set_title("Approaching equilibrium feasibility")
    a.legend(loc="upper left", borderaxespad=.08, ncol=1, labelspacing=.18, handlelength=2.)
    dump(f, "size")


def resources():
    f, ax = plt.subplots(1, 2, figsize=(6.98, 2.25))
    f.subplots_adjust(left=.085, right=.98, bottom=.21, top=.83, wspace=.32)
    a = ax[0]
    d, G, rat = data("attempts", "d G quadratic_ratio")
    for choose, color, name in ((d > 0, blue, "Toward later"), (d < 0, red, "Toward earlier")):
        a.loglog(np.abs(d[choose]), G[choose], color=color, label=name)
    x = np.geomspace(1.e-3, .25, 50)
    a.loglog(x, 64*x*x, ":", lw=1.1, color=gray, label=r"$64d^2$")
    a.set_xlim(.001, .55)
    a.set_ylim(4.e-5, 15)
    a.set_xlabel(r"Absolute excess per attempt  $|d|$")
    a.set_ylabel("Cost per attempt")
    a.set_title("(a)  Fixed attempt count")
    a.legend(loc="upper left", fontsize=7.4, borderaxespad=.1, labelspacing=.23)
    a = ax[1]
    n, x, val, low = data("joint", "sites X Sigma minimum")
    for h, color, label, marker in [(-.08, blue, "Later", "o"), (.027, red, "Earlier", "^"),
                                     (-.21, sea, "High activity", "s")]:
        subset = x == h
        a.loglog(n[subset], (val-low)[subset], marker+"-", color=color, label=label, ms=3.6)
    a.set_xlabel("Sites in the construction")
    a.set_ylabel(r"Gap above infimum")
    a.legend(loc="lower left", fontsize=7.4, borderaxespad=.1, labelspacing=.2)
    a.set_title("(b)  Fixed attempts and jumps")
    a.yaxis.set_major_locator(LogLocator(numticks=6))
    a.set_ylim(1.e-9, .08)
    dump(f, "budgets")


if __name__ == "__main__":
    schematic()
    optimum()
    finite_size()
    resources()
