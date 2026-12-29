"""Render publication figures only from the tables shipped with the paper."""
import csv
from pathlib import Path
from fractions import Fraction
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter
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


def col(series, field):
    return np.array([float(v[field]) for v in series])


def differences():
    fig, (a, b, c) = plt.subplots(1, 3, figsize=(7.04, 2.34),
                                  gridspec_kw={"width_ratios": [1, 1.06, 1.04]})
    fig.subplots_adjust(left=.012, right=.988, top=.834, bottom=.21, wspace=.43)
    a.axis("off")
    a.set(xlim=(-.12, 3.12), ylim=(-.78, 1.68))
    a.set_title("(a)  Matched chains")
    for row, y, color in zip(rows("matched"), [1.12, -.11], [blue, red]):
        a.plot([0, 3], [y, y], color=gray, lw=1.3)
        a.scatter([0, 3], [y]*2, color=[ink, "white"], edgecolors=ink,
                  marker="s", s=49, zorder=3)
        a.scatter([1, 2], [y]*2, s=60, edgecolors=color, facecolors="white",
                  zorder=3, linewidth=1.45)
        for j, r in enumerate(row["series_r"].split()):
            a.text(j+.5, y+.13, r, ha="center", va="bottom", color=ink)
        a.text(0., y-.28, row["label"], ha="center", va="top", weight="bold", color=color)
        a.text(1.67, y-.28, "$c_3 = "+f'{float(Fraction(row["c3"])):.4f}'+"$",
               ha="center", va="top", color=color)
    a.text(1.5, -.96, r"$G=1/10,\ \ F=1/2$", ha="center", va="top")
    b.set_title("(b)  Third cumulant")
    r = rows("channels")
    for ax in [b, c]:
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(3.6, 111)
        ax.set_xlabel("Sites $n$")
        ax.xaxis.set_major_locator(FixedLocator([4, 8, 16, 32, 64, 96]))
        ax.xaxis.set_major_formatter(FuncFormatter(lambda x, p: str(int(x))))
        ax.minorticks_off()
        ax.grid(which="major", axis="y", color=pale, lw=.7)
    for label, title, marker, color, ls in [
            ("macroscopic", r"$R=n$", "s", red, "-"),
            ("square_root", r"$R=\sqrt{n}$", "^", sea, "--"),
            ("unit", r"$R=1$", "o", blue, "-")]:
        group = [v for v in r if v["family"] == label]
        for ax, series in [(b, col(group, "third")-1/15), (c, col(group, "excess"))]:
            ax.plot(col(group, "n"), series, marker=marker, color=color, ls=ls, ms=3.5,
                    markeredgewidth=.85, mfc="white", lw=1.1, label=title)
            ax.set(ylim=(.0016, .175))
            ax.yaxis.set_major_locator(FixedLocator([.002, .01, .05, .15]))
            ax.yaxis.set_major_formatter(FuncFormatter(lambda x, p: f"{x:g}".lstrip("0")))
    b.set_ylabel(r"$c_3-1/15$")
    c.set_title("(c)  Excess noise")
    c.set_ylabel(r"$F-1/3$")
    b.legend(loc="lower left", labelspacing=.12, handletextpad=.35, borderaxespad=.05)
    dump(fig, "chains")


def geometry():
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.02, 2.4))
    fig.subplots_adjust(left=.078, bottom=.212, top=.842, right=.981, wspace=.32)
    a.set_title("(a)  Splitting of the two counting functions")
    r = rows("scan")
    a.axvline(0., color=pale, lw=1)
    a.axhline(0., color=gray, ls=":", lw=.85)
    field, diff = col(r, "field"), col(r, "diff")
    # Display the signed splitting, divided by lambda^2. The value at 0 is zero.
    delta = np.divide(diff, field**2, where=field != 0., out=np.zeros_like(field))
    a.plot(field, 1e3*delta, color=blue, lw=1.65)
    a.set_xlabel(r"Counting field $\lambda$")
    a.set_ylabel(r"$10^3(\Psi_A-\Psi_B)/\lambda^2$")
    a.set_xlim(-3, 3)
    a.text(.03, .91, r"$\Psi_A<\Psi_B$ for $\lambda<0$", transform=a.transAxes,
           va="top", color=blue, fontsize=7.7)
    a.text(.97, .20, r"$\Psi_A>\Psi_B$ for $\lambda>0$", ha="right", va="bottom",
           transform=a.transAxes, color=blue, fontsize=7.7)
    assert np.all(delta[field < 0] < 0) and np.all(delta[field > 0] > 0)
    b.set_title("(b)  Two balls in four dimensions")
    b.set_xlabel(r"Radius $\ell$ of each ball")
    b.set_ylabel(r"$G/(2\pi^2\ell^2)$")
    b.set(xlim=(1.8, 8.2), ylim=(.10, 1.18))
    b.set_xticks(range(2, 9))
    b.set_yticks([.25, .5, .75, 1])
    for y, label in [(1, "Radial flux"), (.25, "Bodineau and Derrida, v1, Eq. (3.20)")]:
        b.axhline(y, color=gray, ls=":", lw=.85)
        b.text(2., y+.033, label, va="bottom", color=gray, fontsize=7.5)
    table = rows("balls")
    for side, marker, color in [(32, "o", red), (48, "^", sea), (72, "s", blue)]:
        g = [v for v in table if int(v["dim"]) == 4 and int(v["side"]) == side]
        b.plot(col(g, "radius"), col(g, "ratio"), label=f"$L={side}$", marker=marker,
               ms=4, mfc="white", color=color, lw=1.05)
    b.legend(ncol=3, loc="lower center", bbox_to_anchor=(.5, .29), handletextpad=.3,
             columnspacing=.75)
    dump(fig, "contacts")


if __name__ == "__main__":
    differences()
    geometry()
