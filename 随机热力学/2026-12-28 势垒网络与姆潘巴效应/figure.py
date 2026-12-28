"""Figures from the checked CSV files. Run verify.py first."""
from pathlib import Path
import csv
import os
from fractions import Fraction as F
os.environ["SOURCE_DATE_EPOCH"] = "1798416000"
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mt
import numpy as np

OUT = Path(__file__).resolve().parent
ink, steel, sea, orange, grey = "#143755", "#557189", "#007772", "#bd4725", "#d9e5ed"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8.5, "axes.linewidth": 0.65,
                     "text.color": ink, "axes.labelcolor": ink, "xtick.color": ink,
                     "ytick.color": ink, "axes.edgecolor": steel, "mathtext.fontset": "dejavusans",
                     "axes.spines.right": False, "axes.spines.top": False,
                     "xtick.direction": "out", "ytick.direction": "out", "pdf.fonttype": 42,
                     "xtick.major.size": 3, "ytick.major.size": 3, "legend.frameon": False})


def read(stem):
    with (OUT/(stem+".csv")).open(encoding="utf8") as stream:
        return list(csv.DictReader(stream))


def save(fig, stem):
    fig.savefig(OUT/(stem+".pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(OUT/(stem+".png"), dpi=300)
    plt.close(fig)


def title(ax, s):
    ax.set_title(s, fontsize=9.1, color=ink, loc="left", pad=6, fontweight="bold")


def comparison():
    orders, traces = read("orders"), read("cooling")
    fig = plt.figure(figsize=(7.06, 2.50))
    left = fig.add_axes((0.012, 0.090, 0.446, 0.799))
    right = fig.add_axes((0.565, 0.208, 0.411, 0.675))
    title(left, "(a)  A single change of order")
    left.set_xlim(-0.90, 3.45)
    left.set_ylim(-0.72, 2.26)
    left.axis("off")
    for j, order in enumerate(("4 13 11 12", "4 13 12 11")):
        row = next(r for r in orders if r["order"] == order)
        y = 1.77-1.46*j
        left.text(-0.66, y, "AB"[j], ha="center", va="center", fontsize=11, weight="bold")
        left.text(1.5, y-0.63, ("No slow-mode cancellation", "Exact cancellation possible")[j],
                  fontsize=8.3, color=(steel, sea)[j], va="center", ha="center")
        for x in range(3):
            z = F(row["H"+str(x+1)])*1330
            left.plot([x, x+1], [y]*2, color=steel, lw=1.5,
                      ls="-" if z else (0, (1.5, 1.6)), zorder=0)
            left.text(x+0.5, y+0.16, f"{int(z):+}" if z else "0",
                      color=orange if z>0 else sea if z<0 else steel, fontsize=7.8,
                      ha="center", va="bottom")
        for x, s in enumerate(order.split()):
            left.scatter(x, y, s=316, color=ink, zorder=1)
            left.text(x, y, s, fontsize=8.3, color="white", ha="center", va="center",
                      weight="bold", zorder=2)
    title(right, "(b)  Visible lead on A")
    d = [x for x in traces if x["path"] == "A"]
    t = [float(x["t"]) for x in d]
    right.axhspan(0.005, 1/72, color="#e7f3f0", zorder=-5)
    right.axhline(0.005, lw=0.85, color=steel, dashes=[2, 2])
    for key, color, style in [("D_hot", orange, "-"), ("D_warm", sea, "--")]:
        right.loglog(t, [float(x[key]) for x in d], color=color, lw=1.8, ls=style)
    right.set_ylim(1e-8, 0.24)
    right.set_xlim(1e-4, 3e5)
    right.set_xlabel("Time after quench")
    right.set_ylabel("Total variation")
    right.set_yticks([1e-8, 1e-6, 1e-4, 1e-2])
    right.set_xticks([1e-4, 1e-2, 1, 1e2, 1e4])
    right.xaxis.set_minor_locator(mt.NullLocator())
    right.yaxis.set_minor_locator(mt.NullLocator())
    right.text(6, 0.033, "warm", color=sea, weight="bold", fontsize=8)
    right.text(13, 2.7e-7, "hot", color=orange, weight="bold", fontsize=8)
    right.text(0.00026, 0.00048, r"$q=1/200$", color=steel, fontsize=8)
    save(fig, "two_paths")


def separation():
    fig = plt.figure(figsize=(7.06, 2.54))
    left = fig.add_axes((0.096, 0.213, 0.374, 0.665))
    right = fig.add_axes((0.598, 0.213, 0.384, 0.665))
    title(left, "(a)  Exact designs on B")
    d = read("spectrum")
    x = np.array([1/float(row["delta"]) for row in d])
    vals = lambda k: [float(row[k]) for row in d]
    left.loglog(x, vals("rate4"), "--", color=steel, lw=1.15)
    left.loglog(x, vals("rate3"), "-", color=sea, lw=1.35)
    left.loglog(x, vals("lower3"), "o", color=orange, mfc="white", ms=4, mew=1)
    left.axhline(1, color=ink, lw=0.85)
    left.text(41, 15, r"$\lambda_4$", color=steel)
    left.text(1400, 6.6, r"$\lambda_3$", color=sea)
    left.text(12500, 1.5, r"$\lambda_2=1$", color=ink)
    left.text(19, 14000, "○  certified lower bound", fontsize=7.7, color=orange)
    left.set_xlabel(r"Inverse step scale  $1/\delta$")
    left.set_ylabel("Decay rate")
    left.set_xlim(8, 1.3e6)
    left.set_ylim(0.62, 9e4)
    left.set_xticks([1e1, 1e2, 1e3, 1e4, 1e5, 1e6])
    left.set_yticks([1, 1e1, 1e2, 1e3, 1e4, 1e5])
    left.xaxis.set_minor_locator(mt.NullLocator())
    left.yaxis.set_minor_locator(mt.NullLocator())
    title(right, "(b)  The five-state path")
    rows = sorted(read("five"), key=lambda r: float(F(r["gap"])), reverse=True)[:3]
    for k, r in enumerate(rows):
        y = 2-k
        g = 1000*float(F(r["gap"]))
        right.barh(y, g, height=0.29, color=sea if k==0 else steel)
        right.text(g+0.1, y, f"{g:.2f}", va="center", fontsize=8)
        label = r["blocks"].replace(" / ", "  |  ").replace(" ", "\u2009")
        right.text(0, y+0.27, label, color=ink, fontsize=8, weight="bold")
    right.set_ylim(-0.46, 2.79)
    right.set_xlim(0, 5.98)
    right.set_yticks([])
    right.set_xlabel(r"Visible margin  $10^3(d_w-d_h)$")
    right.spines["left"].set_visible(False)
    right.set_xticks(range(6))
    save(fig, "contrasts")


if __name__ == "__main__":
    comparison()
    separation()
