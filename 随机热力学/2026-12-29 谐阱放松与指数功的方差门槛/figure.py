"""Render the four manuscript figures from the saved tables, without solves."""
import csv
import json
from fractions import Fraction
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


mpl.rcParams.update({
    "font.size": 9.4, "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
    "text.color": "#172d42", "axes.labelcolor": "#172d42", "axes.edgecolor": "#617489",
    "axes.linewidth": .7, "axes.spines.top": False, "axes.spines.right": False,
    "xtick.color": "#31475b", "ytick.color": "#31475b", "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5, "legend.frameon": False, "legend.fontsize": 8.4,
    "lines.linewidth": 1.9, "axes.axisbelow": True, "pdf.fonttype": 42,
    "figure.dpi": 120, "savefig.dpi": 300,
})
ink, teal, rust = "#173e65", "#007970", "#ba451e"
light, warm, lilac = "#dde9ef", "#fae9dc", "#6551a0"


def table(stem):
    with Path(stem+".csv").open(encoding="utf8") as f:
        return list(csv.DictReader(f))


def col(rows, name):
    return np.array([float(row[name]) if row[name] else np.nan for row in rows])


def panels(labels, height=2.8):
    fig, axes = plt.subplots(1, 2, figsize=(7.08, height))
    fig.subplots_adjust(left=.088, bottom=.186, right=.977, top=.862, wspace=.315)
    for ax, label, letter in zip(axes, labels, ("a", "b")):
        ax.set_title(f"({letter})  {label}", loc="left", pad=9, fontsize=10,
                     fontweight="bold", color=ink)
        ax.grid(axis="y", color=light, lw=.65)
        ax.tick_params(length=3)
    return fig, *axes


def finish(fig, name):
    fig.savefig(name+".pdf", metadata={"Creator": "figure.py", "CreationDate": None,
                                        "ModDate": None, "Title": name})
    fig.savefig(name+".png", metadata={"Software": "figure.py"})
    plt.close(fig)


def costs():
    fig, left, right = panels(["Protocols at $T=4.1$", "Time for finite variance"])
    rows = table("curves")
    for key, color, style, label in [("optimal", teal, "-", r"Minimum $M_2$"),
                                      ("mean", rust, "--", "Minimum mean work")]:
        x = np.r_[0., col(rows, "t"), 4.1]
        y = np.r_[1., col(rows, key), .25]
        left.plot(x, y, color=color, linestyle=style, label=label)
    exact = json.loads(Path("exact.json").read_text(encoding="utf8"))
    holds = exact["strict_four"]["holds"]
    t = np.r_[0., np.cumsum([float(Fraction(x["tau"])) for x in holds])]
    k = [float(Fraction(x["k"])) for x in holds]
    left.step(np.r_[0., t, t[-1]], [1.]+k+[.25, .25], where="post",
              lw=1.35, color=ink, label="Four holds", alpha=.93)
    left.scatter([0., 4.1], [1., .25], s=15, color=ink, zorder=5)
    left.set(xlim=(-.1, 4.2), ylim=(.207, 1.045), xlabel=r"Time $t$", ylabel="Stiffness",
             xticks=[0, 1, 2, 3, 4.1], yticks=[.25, .5, .75, 1.])
    left.legend(loc="upper right", handlelength=2.25, labelspacing=.4, borderpad=.2)
    w = table("window")
    n = col(w, "n")
    right.set(xlim=(1.65, 10.4), ylim=(3.965, 4.486), xticks=[2, 3, 4, 6, 8, 10],
              xlabel=r"Number of holds $n$", ylabel=r"Critical time $T_n$")
    right.axhspan(3.965, 4., color=warm)
    right.axhline(4., color=teal, ls="--", lw=1.4)
    right.axhline(4.1, color=rust, lw=1.35)
    right.plot(n[:9], col(w, "Tn")[:9], color=ink, lw=1, marker="o", ms=4.2,
               markerfacecolor="white", markeredgewidth=1.35)
    right.text(10.15, 4.115, r"Budget $T=4.1$", ha="right", va="bottom", color=rust, fontsize=8.8)
    right.annotate("Four suffice", xy=(4, 4.092), xytext=(5.25, 4.245), color=ink,
                   arrowprops=dict(arrowstyle="->", color=ink, shrinkB=4, lw=.85))
    right.text(10.18, 4.406, "One hold never suffices", ha="right", color=ink, fontsize=8.5)
    finish(fig, "design")


def angles():
    fig, left, right = panels(["Rotating the final axes", "Optimal stiffness at $T=7$"])
    rows = table("orientation")
    x, tc = col(rows, "angle"), col(rows, "Tc")
    budget = float(rows[0]["T"])
    crossing = np.interp(budget, tc, x)
    left.fill_between(x, tc, 3.3, color=warm)
    left.plot(x, tc, color=ink)
    left.axhline(budget, color=teal, ls="--", lw=1.5)
    left.scatter([crossing], [budget], color=teal, marker="o", s=19, zorder=3)
    left.text(5, 6.67, r"$M_2<\infty$ attainable", color=ink, fontsize=8.7)
    left.text(85, 4., "All variances diverge", color=rust, ha="right", fontsize=8.6)
    left.text(87, budget-.23, r"$T=5.6$", ha="right", color=teal, fontsize=8.6)
    left.set(xlim=(0, 90), ylim=(3.3, 7.33), ylabel="Duration",
             xlabel="Relative angle (degrees)", xticks=[0, 15, 30, 45, 60, 75, 90])
    rows = table("matrix_path")
    for key, color, style, a, b in [("11", ink, "-", 2, .28), ("22", rust, "--", .9, .7),
                                    ("12", teal, "-.", .65, -.09)]:
        right.plot(np.r_[0, col(rows, "t"), 7], np.r_[a, col(rows, "K"+key), b],
                   color=color, linestyle=style, label=r"$K_{"+key+"}$")
        right.scatter([0, 7], [a, b], s=13, color=color)
    right.axhline(0, color="#8296a7", lw=.85)
    right.set(xlim=(-.2, 7.2), ylim=(-.2, 2.1), xticks=[0, 1, 2, 3, 4, 5, 6, 7],
              xlabel=r"Time $t$", ylabel="Matrix entry")
    right.legend(ncol=1, loc="upper right", labelspacing=.3)
    finish(fig, "rotation")


def windows():
    fig, left, right = panels(["Extra time for discrete control", "Loss near the threshold"])
    rows = table("window")
    n = col(rows, "n")
    c = float(rows[0]["C2"])
    limit = float(rows[0]["predicted"])
    for ax in (left, right):
        ax.set_xscale("log", base=2)
        ax.set_xticks([2, 4, 8, 16, 32, 128, 512], labels=[2, 4, 8, 16, 32, 128, 512])
        ax.set_xlabel(r"Number of holds $n$")
        ax.set_xlim(1.8, 570)
    left.set_yscale("log")
    left.plot(n, col(rows, "penalty"), marker="o", ms=3.6, color=ink, mfc="white",
              lw=1.1, label="Exact design")
    left.plot(n, c/n**2, color=rust, lw=1.3, ls="--", label=r"$C_2/n^2$")
    left.set(ylabel=r"Time penalty $T_n-4$", ylim=(2.5e-6, 1.))
    left.legend(loc="upper right")
    right.plot(n, col(rows, "M2_by_n"), color=ink, marker="o", ms=3.7, mfc="white",
               lw=1.3, label="Extended last hold")
    right.plot(n, col(rows, "continuous_by_n"), color=teal, label="Continuous optimum")
    right.axhline(limit, color=rust, ls="--", lw=1.2)
    right.text(450, limit+.13, r"Discrete limit $2.6315$", ha="right", color=rust, fontsize=8.6)
    right.set(ylim=(1.13, 4.73), ylabel=r"Second moment $M_2/n$")
    right.legend(loc="upper right", labelspacing=.4, handlelength=1.8)
    finish(fig, "holds")


def estimation():
    fig, left, right = panels(["Best moment index", "Finite samples in a quench"])
    rows = table("risk")
    left.axhspan(1.25, 2., color=warm)
    left.axhline(2, color=rust, ls="--", lw=1.25)
    left.plot(col(rows, "T"), col(rows, "rho"), color=ink)
    left.scatter([4.], [2.], s=23, color=rust, zorder=4)
    left.text(.38, 2.7, "Finite variance\nis possible", color=teal)
    left.text(9.63, 1.53, "Infinite variance\nfor every design", ha="right", color=rust)
    left.set(xlim=(0, 10), ylim=(1.25, 3.1), xticks=[0, 2, 4, 6, 8, 10],
             xlabel=r"Duration $T$", ylabel=r"Moment index $\rho$")
    rows = table("pareto")
    right.axhline(1, color="#617489", lw=1)
    for rho, color, style, marker in [(1.5, ink, "-", "o"), (2, rust, "--", "s"), (3, teal, ":", "^")]:
        data = [r for r in rows if float(r["rho"]) == rho and int(r["N"]) >= 10]
        right.plot(np.log10(col(data, "N")), col(data, "mse_ratio"), ls=style, color=color,
                   label=r"$\rho="+str(rho)+"$", marker=marker, ms=4, mfc="white", lw=1.4)
    right.set(ylim=(.68, 1.045), xlim=(.75, 16.45), xticks=[1, 4, 8, 12, 16],
              xlabel=r"Sample size $\log_{10}N$", ylabel="MSE / leading term")
    right.legend(loc="lower right", labelspacing=.35)
    finish(fig, "sampling")


if __name__ == "__main__":
    costs()
    angles()
    windows()
    estimation()
