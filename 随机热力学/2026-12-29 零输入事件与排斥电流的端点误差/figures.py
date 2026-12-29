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


def points(table, x, y, cond):
    return np.array([(float(r[x]), float(r[y])) for r in table if cond(r)]).T


def frame(ax, text):
    ax.set_title(text)
    ax.grid(axis="y", color=pale, linewidth=.75)
    ax.set_axisbelow(True)


def layers():
    fig, ax = plt.subplots(1, 2, figsize=(6.96, 2.48))
    fig.subplots_adjust(left=.08, bottom=.19, right=.981, top=.86, wspace=.32)
    frame(ax[0], "(a)  One channel per layer")
    tab = rows("layers")
    for rem, col, mark, label in [(1, blue, "o", "Odd $L$"), (0, sea, "s", "Even $L$")]:
        x, y = points(tab, "L", "defect_over_noise",
                      lambda r: r["w"] == "1" and int(r["L"]) % 2 == rem)
        ax[0].plot(x, y, color=col, marker=mark, ms=3.4, label=label)
    ax[0].set(xlabel="Number of links  $L$", ylabel=r"$D(0)/\varepsilon$",
              xticks=[2, 6, 10, 14, 18], yticks=[3, 4, 5, 6, 7, 8], ylim=(2.45, 8.55))
    ax[0].legend(loc="lower right", ncol=2, columnspacing=.95)
    frame(ax[1], "(b)  Broadening three fixed lengths")
    for L, col, mark in [(3, blue, "o"), (4, red, "s"), (5, sea, "^")]:
        x, y = points(tab, "B_over_G", "remainder", lambda r: int(r["L"]) == L)
        ax[1].loglog(x, y, marker=mark, ms=3.4, color=col, label=f"$L={L}$")
    ax[1].set(xlabel="Two-particle contribution  $B/G$", ylabel=r"$D(0)-T/G$")
    ax[1].legend(loc="upper left", handlelength=1.2, borderaxespad=.28)
    dump(fig, "width")


def pair():
    fig, ax = plt.subplots(1, 2, figsize=(6.96, 2.48))
    fig.subplots_adjust(left=.08, bottom=.19, right=.981, top=.86, wspace=.32)
    frame(ax[0], "(a)  Identical input data")
    tab = rows("reconstruction")
    for key, col, mark, label in [("rate_even", blue, "o", "Even array"),
                                  ("rate_odd", red, "s", "Odd array"),
                                  ("estimate", sea, "^", "One estimate")]:
        x, y = points(tab, "k", key, lambda r: True)
        ax[0].semilogx(x, y, marker=mark, color=col, ms=3.5, label=label)
    ax[0].set(xlabel="Matched orders minus one  $k$", ylabel="No-input cost  $J$",
              xticks=[2, 4, 8, 16, 32, 64, 128, 256], ylim=(1.53, 2.02))
    ax[0].xaxis.set_major_formatter(ScalarFormatter())
    ax[0].minorticks_off()
    ax[0].legend(loc="lower right")
    frame(ax[1], "(b)  Adding the same long chain")
    mix = rows("dilution")
    for k, col, mark in [(2, blue, "o"), (4, red, "s"), (8, sea, "^")]:
        x, y = points(mix, "epsilon", "gap_over_noise", lambda r: int(r["k"]) == k)
        ax[1].semilogx(x, y, marker=mark, color=col, ms=3.1, label=f"$k={k}$")
    ax[1].set(xlabel=r"Excess noise  $\varepsilon$", ylabel=r"$(J_+-J_-)/\varepsilon$",
              ylim=(0., 1.0), yticks=[0, .25, .5, .75, 1.])
    ax[1].invert_xaxis()
    ax[1].legend(loc="lower center", ncol=3, columnspacing=.9, borderaxespad=.18)
    dump(fig, "ambiguity")


def angles():
    fig, ax = plt.subplots(1, 2, figsize=(6.96, 2.52))
    fig.subplots_adjust(left=.105, bottom=.19, right=.98, top=.86, wspace=.36)
    frame(ax[0], "(a)  Suppression down to zero input")
    tab = rows("angles")
    for case, col, label, ls in [("single", sea, "One site", "-"),
                                  ("bridge", blue, "Bridge", "-"),
                                  ("L4w1", red, "Chain", "--"),
                                  ("L3w3", ink, "Layers", ":")]:
        x, y = points(tab, "angle_fraction", "ratio", lambda r: r["case"] == case)
        ax[0].plot(x, y, color=col, label=label, ls=ls)
    ax[0].set(xlabel=r"Angle  $2\theta/\pi$", ylabel=r"$D(\cos^2\theta)/(\varepsilon\theta^4)$",
              xticks=[0, .25, .5, .75, 1.], xlim=(0, 1.02))
    ax[0].legend(ncol=2, columnspacing=.8, loc="upper left", borderaxespad=.25)
    frame(ax[1], "(b)  Same moments, different costs")
    tab = rows("reconstruction")
    for key, col, mark, label in [("scaled_worst", blue, "o", "Larger error"),
                                  ("scaled_half_gap", red, "s", "Half the gap")]:
        x, y = points(tab, "k", key, lambda r: True)
        ax[1].semilogx(x, y, marker=mark, color=col, ms=3.5, label=label)
    ax[1].set(xlabel="Matched orders minus one  $k$", ylabel=r"Cost difference times $k$",
              xticks=[2, 4, 8, 16, 32, 64, 128, 256], ylim=(.12, .70))
    ax[1].xaxis.set_major_formatter(ScalarFormatter())
    ax[1].minorticks_off()
    ax[1].legend(loc="center right")
    dump(fig, "checks")


if __name__ == "__main__":
    layers()
    pair()
    angles()
