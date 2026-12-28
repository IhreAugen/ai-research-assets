"""Generate both figures from the deposited tables. No simulation is performed."""
from pathlib import Path
from fractions import Fraction
import csv
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import FormatStrFormatter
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


def contacts():
    def take(k, col):
        return np.array([float(x[col]) for x in boxes if x["kind"] == k])
    boxes = data("boxes.csv")
    fig, ax = plt.subplots(1, 3, figsize=(7, 2.38))
    fig.subplots_adjust(left=.083, right=.988, bottom=.194, top=.872, wspace=.49)
    for i in (0, 1, 2):
        a = ax[i]
        a.yaxis.grid(True, color="#DAE3EA", lw=.55)
        a.set_axisbelow(True)
        a.yaxis.set_major_formatter(FormatStrFormatter("%.3f" if i != 1 else "%.2f"))
        for kind, marker, color, name in (
            ("a" if i < 2 else "c", "o", ink, "opposite" if i < 2 else "one pin"),
            ("b" if i < 2 else "d", "s", coral, "same edge" if i < 2 else "four pins"),
        ):
            y = take(kind, "scaled" if i == 1 else "F")
            a.plot(take(kind, "L"), y, marker=marker, ms=3.4, mfc="white", mew=.9,
                   lw=1.2, color=color, label=name)
        a.set_title(["(a)  Square", "(b)  Rescaled excess", "(c)  Cube"][i])
        a.set_xlabel(r"side $L$")
        if i == 0:
            a.axhline(1/3, color=grey, ls=(0, (3, 2)), lw=.95)
            a.set_ylim(.330, .403)
            a.set_yticks([1/3, .35, .37, .39])
            a.set_ylabel(r"$F$")
            a.legend(loc="upper right")
        if i == 1:
            a.set_ylim(.246, .309)
            a.set_ylabel(r"$R^3(F-1/3)$")
            a.set_yticks([.25, .27, .29, .30])
            a.legend(loc="lower right")
        if i < 2:
            a.set_xticks([4, 12, 20, 28])
            a.set_xlim(3, 33)
        if i == 2:
            a.set_ylim(.337, .375)
            a.set_ylabel(r"$F$")
            a.set_xticks([4, 6, 8, 10])
            a.set_xlim(3.7, 11.38)
            a.set_yticks([.34, .35, .36, .37])
            a.legend(loc="upper right")
    save(fig, "contacts")


def pendant():
    table = data("pendant.csv")
    xs = np.array([float(Fraction(x["rate"])) for x in table])
    f = np.array([float(Fraction(x["F"])) for x in table])
    fig, (scheme, a) = plt.subplots(1, 2, figsize=(6.75, 2.52),
                                   gridspec_kw={"width_ratios": [1, 1.46]})
    fig.subplots_adjust(left=.03, right=.981, bottom=.196, top=.874, wspace=.38)
    scheme.set_title("(a)  A branch with zero mean flow")
    scheme.set_axis_off()
    scheme.set_xlim(-.42, 3.42)
    scheme.set_ylim(-1.32, 1.68)
    scheme.plot([0, 3], [0, 0], color=ink, lw=1.8)
    scheme.plot([1, 1], [0, 1.07], color=coral, lw=1.8)
    for j in range(4):
        scheme.plot(j, 0, "s" if j in (0, 3) else "o", color=ink,
                    ms=8, mew=1.35, mfc=ink if j in (0, 3) else "white")
        scheme.text(j, -.35, [r"$1$", r"$2/3$", r"$1/3$", r"$0$"][j], ha="center")
        if j < 3:
            scheme.text(j+.5, .17, "1", color=grey, ha="center", fontsize=7.8)
    scheme.plot(1, 1.07, "o", color=coral, mfc="white", mew=1.35, ms=8)
    scheme.text(1.25, 1.07, r"$h=2/3$", va="center", color=coral)
    scheme.text(.75, .52, r"$g$", ha="right", color=coral)
    scheme.text(1.5, -.96, r"$G=1/3$ for every $g$", color=sea, ha="center", fontsize=8.7)
    a.set_title("(b)  Same conductance, different noise")
    t = np.linspace(0, 1, 201)
    a.plot(t, (8+t)/(3*(6+t)), color=coral, lw=1.7)
    a.plot(xs/(1+xs), f, "o", ms=4.2, mec=ink, mfc="white", mew=1, ls="none")
    a.set(xlim=(-.03, 1.03), ylim=(.427, .447), ylabel=r"$F$", xlabel=r"$g/(1+g)$")
    a.set_yticks([3/7, 17/39, 4/9], labels=[r"$3/7$", r"$17/39$", r"$4/9$"])
    a.set_xticks([0, .25, .5, .75, 1])
    a.yaxis.grid(True, color="#D5E0E6", lw=.6)
    a.set_axisbelow(True)
    a.text(.97, .445, r"$F=(9g+8)/(21g+18)$", ha="right", color=coral, fontsize=8.0)
    a.text(.06, .430, "exact generator", ha="left", color=ink)
    save(fig, "pendant")


if __name__ == "__main__":
    contacts()
    pendant()
