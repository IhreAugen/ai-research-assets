"""Rebuild camera plots from the archived tables and the explicit limit laws."""
import csv
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
import numpy as np

from limits import BEST_GAIN, BEST_SPACING, continuous, weak_gain

mpl.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
    "font.size": 9.6, "xtick.labelsize": 8.6, "ytick.labelsize": 8.6, "axes.axisbelow": True,
    "axes.edgecolor": "#698092", "text.color": "#19364a", "axes.labelcolor": "#19364a",
    "axes.linewidth": .65, "axes.spines.top": False, "axes.spines.right": False,
    "xtick.color": "#375266", "ytick.color": "#375266", "legend.fontsize": 8.4,
    "legend.frameon": False, "lines.linewidth": 1.95, "pdf.fonttype": 42,
    "savefig.dpi": 280, "lines.solid_capstyle": "round", "figure.dpi": 120})
navy, sea, rust, lilac = "#143f63", "#007c74", "#bf481d", "#655198"
ice, ivory, grey = "#d8e7ee", "#fff3e7", "#627b8d"


def table(name):
    with Path(name+".csv").open(encoding="utf8") as f:
        return list(csv.DictReader(f))


def col(data, key):
    return np.array([float(row[key]) for row in data])


def init(titles, size=2.9):
    f, axes = plt.subplots(1, 2, figsize=(7.05, size))
    f.subplots_adjust(left=.091, right=.977, top=.85, bottom=.195, wspace=.35)
    for i, (ax, text) in enumerate(zip(axes, titles)):
        ax.set_title("("+chr(97+i)+")  "+text, color=navy, fontsize=10, fontweight="bold",
                     pad=10, loc="left")
        ax.grid(axis="y", color=ice, linewidth=.68)
        ax.tick_params(which="major", length=3, pad=3)
    return f, *axes


def finish(fig, name):
    fig.savefig(name+".pdf", metadata={"Creator": "figure.py", "CreationDate": None,
                                        "ModDate": None, "Title": name})
    fig.savefig(name+".png", metadata={"Software": "figure.py"})
    plt.close(fig)


def pct(axis, digits=0):
    axis.yaxis.set_major_formatter(FuncFormatter(lambda y, _: f"{y:.{digits}f}%"))


def resolution():
    f, ax, bx = init(["Which motion survives?", "What is one frame worth?"])
    data = table("resolution")
    x = col(data, "a")
    for key, color, ls, lab in [("clean", navy, "-", "No error"), ("r01", sea, "--", r"$r=0.1$"),
                               ("r1", rust, "-.", r"$r=1$")]:
        ax.semilogx(x, 100*col(data, key), color=color, ls=ls, label=lab)
    ax.set(xlim=(.04, 40), ylim=(-1, 103), xlabel=r"Frame period  $a=\Delta/m$",
           ylabel=r"Information retained  $F$")
    ax.xaxis.set_major_locator(FixedLocator([.05, .2, 1, 5, 20]))
    ax.xaxis.set_major_formatter(FuncFormatter(lambda t, _: f"{t:g}"))
    ax.xaxis.set_minor_locator(NullLocator())
    ax.legend(loc="upper right", handlelength=2.1)
    pct(ax)
    ax.scatter([1., 10.], [92.391133, 9.891193], color=navy, edgecolors="white", s=32, lw=.7, zorder=4)
    x0 = 3.2903547158
    bx.plot(x, col(data, "per_frame"), color=sea)
    bx.vlines(x0, 0, 1.58556558, color=rust, linewidth=1.05, ls="--")
    bx.scatter([x0], [1.58556558], color=rust, edgecolors="white", s=36, lw=.7, zorder=5)
    bx.annotate(r"Peak at $a=3.29035$", (x0, 1.58556), xytext=(5.1, 1.67), color=rust,
                fontsize=8.9, va="center", arrowprops={"arrowstyle": "-", "color": rust, "lw": .8})
    bx.set(xlim=(0, 12), ylim=(0, 1.81), xlabel=r"Frame period  $a=\Delta/m$",
           ylabel=r"Clean information per frame  $aF$", xticks=np.arange(0, 13, 2),
           yticks=[0, .4, .8, 1.2, 1.6])
    finish(f, "frames")


def budget():
    f, ax, bx = init(["A finite period can win", "When precision is scarce"])
    rows = table("budget")
    ax.axhline(0., color=grey, lw=.9)
    for L, c, ls, lab in [(3., navy, "--", "3"), (4.077430725783842, sea, "-", "4.07743"),
                          (5., rust, "-.", "5")]:
        d = [r for r in rows if float(r["lam"]) == L]
        ax.plot(np.r_[0., col(d, "a")], np.r_[0., (col(d, "gain")-1)*100],
                color=c, ls=ls, label=r"$\lambda=$"+lab)
    ax.scatter([2.90915638], [0], color=sea, edgecolors="white", s=32, lw=.7, zorder=5)
    ax.set(xlim=(0, 4.1), ylim=(-.78, .36), xlabel=r"Frame period  $a$",
           ylabel=r"Gain over dense sampling", xticks=[0, 1, 2, 3, 4], yticks=[-.6,-.4,-.2,0,.2])
    ax.legend(loc="lower left", fontsize=8.3, labelspacing=.25)
    pct(ax, 1)
    bx.axhline(0, color=grey, lw=.9)
    x = np.linspace(.01, 2, 300)
    for L, c, ls, lab in [(100., lilac, "--", "10^2"), (10000., sea, "-.", "10^4")]:
        d = [r for r in rows if float(r["lam"]) == L]
        bx.plot(col(d, "b"), (col(d, "gain")-1)*100, color=c, ls=ls, label=r"$\lambda="+lab+"$")
    bx.plot(x, (weak_gain(1+2/x**2)-1)*100, color=navy, label="Limit")
    bx.scatter([BEST_SPACING], [100*(BEST_GAIN-1)], color=rust, s=33, lw=.7, zorder=5,
               edgecolors="white")
    bx.text(.85, 23., "21.22%", ha="center", color=rust, fontsize=8.8)
    bx.set(xlim=(0., 1.8), ylim=(-7, 26), xlabel=r"Scaled period  $a/\sqrt{\lambda}$",
           ylabel="Gain over dense sampling", yticks=[-5, 0, 5, 10, 15, 20], xticks=[0,.4,.8,1.2,1.6])
    bx.legend(loc="upper right", fontsize=8.2, handlelength=1.7, labelspacing=.28)
    pct(bx)
    finish(f, "allocation")

def validation():
    f, ax, bx = init(["Information from finite blocks", "Arrow tests on the ring"], 3.)
    rows = [r for r in table("blocks") if float(r["a"]) == 1. and float(r["r"]) == 1.]
    x = col(rows, "gaps")
    ax.fill_between(x, col(rows, "lower"), col(rows, "upper"), color="#e5f2f2")
    for key, color, marker, label in [("upper", rust, "^", "With endpoint data"),
            ("fraction", navy, None, "All frames"), ("lower", sea, "o", "Interior statistic")]:
        ax.semilogx(x, col(rows, key), color=color, marker=marker, ms=4, label=label, base=2)
    ax.xaxis.set_major_formatter(FuncFormatter(lambda t, _: f"{t:g}"))
    ax.set(ylim=(0, .66), xticks=x, xlabel="Gaps in each block", ylabel="Information fraction")
    ax.legend(loc="lower right", fontsize=8.25, labelspacing=.3, handlelength=1.65)
    for j, (key, color, marker, label) in enumerate([("full", navy, "s", "Phase space"),
                 ("a1", sea, "o", r"$a=1$"), ("a4", rust, "^", r"$a=4$")]):
        d = [r for r in table("simulation") if r["sensor"] == key and int(r["steps_per_unit"]) == 8]
        bx.axhline(100*float(d[0]["limiting_error"]), color=color, ls="--", lw=1)
        bx.errorbar(np.arange(3)+(j-1)*.095, col(d, "error")*100, yerr=col(d, "error_se")*196,
                    color=color, marker=marker, ls="none", ms=4.5, elinewidth=1.2, capsize=2,
                    label=label, markeredgecolor="white", markeredgewidth=.55)
    bx.set(xticks=[0,1,2], xticklabels=[64,128,256], xlim=(-.3, 2.3), ylim=(28, 44.5),
           ylabel="Forward error", xlabel=r"Inverse inertial scale  $1/\sqrt{m}$")
    bx.legend(loc="upper right", ncol=3, fontsize=7.7, handlelength=.85, borderpad=.05,
              columnspacing=.9, handletextpad=.35)
    pct(bx)
    finish(f, "validation")


def limit():
    f, ax, bx = init(["Many imprecise frames", "Alternating two settings"])
    x = np.geomspace(.00001, 100, 180)
    ax.semilogx(x, continuous(x)*100, color=navy)
    ax.axhline(50, lw=.9, ls="--", color=grey)
    ax.scatter([.011780806, .489346928], [90, 50], s=28, facecolors=rust, edgecolors="white",
               lw=.6, zorder=5)
    ax.text(.011780806, 82, "90%", color=rust, ha="right", fontsize=8.7)
    ax.text(.82, 53, "50%", color=rust, fontsize=8.7)
    ax.set(ylim=(0, 105), xlim=(.00001, 100), xticks=[1e-5,1e-3,.1,10.],
           ylabel=r"Information retained  $F_{\rm c}$", xlabel=r"Effective noise  $\lambda$")
    pct(ax)
    d = table("alternating")
    for key, c, ls, lab in [("unequal_time", navy, "-", "Timing"), ("unequal_precision", rust, "--",
                            "Precision"), ("both", sea, "-.", "Both")]:
        bx.plot(col(d, "contrast"), (col(d, key)-1)*100, color=c, ls=ls, label=lab)
    bx.axhline(0., color=grey, lw=.8)
    bx.set(ylim=(-8, 24), xlim=(0,1), yticks=[-5, 0, 5, 10, 15, 20],
           ylabel="Weak-budget gain", xlabel="Alternating contrast")
    bx.legend(loc="upper right", fontsize=8.2, labelspacing=.3, handlelength=1.8)
    pct(bx)
    finish(f, "precision")


if __name__ == "__main__":
    resolution()
    budget()
    validation()
    limit()
