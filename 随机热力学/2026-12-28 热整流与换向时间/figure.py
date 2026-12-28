"""Publication figures from CSV data written by verify.py."""
from pathlib import Path
import csv
import json
import os
os.environ["SOURCE_DATE_EPOCH"] = "1798416000"
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np
from fractions import Fraction

OUT = Path(__file__).resolve().parent
ink, steel, sea, orange, grey = "#133955", "#537388", "#007572", "#bd4725", "#dfe9f1"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8.3, "axes.linewidth": 0.65,
                     "text.color": ink, "axes.labelcolor": ink, "xtick.color": ink,
                     "ytick.color": ink, "axes.edgecolor": steel, "mathtext.fontset": "dejavusans",
                     "axes.spines.right": False, "axes.spines.top": False,
                     "xtick.direction": "out", "ytick.direction": "out", "pdf.fonttype": 42,
                     "xtick.major.size": 3, "ytick.major.size": 3, "legend.frameon": False})


def read(stem):
    with (OUT/(stem+".csv")).open(encoding="utf8") as stream:
        return [{k: float(v) for k, v in r.items()} for r in csv.DictReader(stream)]


def col(data, k):
    return np.array([row[k] for row in data])


def save(fig, stem):
    fig.savefig(OUT/(stem+".pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(OUT/(stem+".png"), dpi=280)
    plt.close(fig)


def title(ax, s):
    ax.set_title(s, fontsize=9.0, color=ink, loc="left", pad=6, fontweight="bold")


def draw():
    fig = plt.figure(figsize=(7.06, 2.04))
    a = fig.add_axes((0.01, .16, .485, .69))
    b = fig.add_axes((.605, .20, .372, .65))
    title(a, "(a)  Two contacts and an alternating path")
    a.axis("off")
    a.set_xlim(-1.13, 4.94)
    a.set_ylim(-.8, 1.67)
    def edge(p, q, color, curve=0):
        a.add_patch(FancyArrowPatch(p, q, arrowstyle="<->", mutation_scale=7, shrinkA=6.3,
                                    shrinkB=6.3, connectionstyle=f"arc3,rad={curve}",
                                    color=color, lw=1.4, zorder=1))
    for y in (0, 1):
        a.plot([-.65,4.94],[y,y], ls=":", c=steel, lw=.7)
        a.text(-.88, y, str(y), ha="right", va="center")
    for k in range(4):
        edge((k, k % 2), (k+1, 1-k % 2), steel if k % 2 == 0 else orange)
    for sign, label, c in ((-1, "L", orange), (1, "R", steel)):
        edge((0, 0), (0, 1), c, .60*sign)
        a.text(-.52 if sign < 0 else .73, .5 if sign < 0 else .34, label, ha="center", va="center", color=c, weight="bold")
    for k in range(5):
        a.scatter(k, k % 2, s=95, c=ink if k == 0 else sea, ec="white", zorder=3)
        a.text(k, 1.25 if k % 2 else -.29, "A" if not k else str(k), ha="center", va="center",
               weight="bold" if not k else "normal")
    a.scatter(0, 1, s=95, c=ink, ec="white", zorder=3)
    a.text(0, 1.25, "B", ha="center", va="center", weight="bold")
    a.text(4.57, 0, "···", ha="center", va="center", fontsize=15)
    a.text(-.54, -.75, "L hot", color=orange, weight="bold")
    a.text(.53, -.75, "R cold", color=steel, weight="bold")
    a.annotate("motion after swap", xy=(2.14, -.67), xytext=(4.92, -.73),
               ha="right", color=sea, fontsize=7.7)
    a.annotate("", xy=(1.95, -.67), xytext=(2.62, -.67),
               arrowprops=dict(arrowstyle="->", color=sea, lw=1.3))
    title(b, "(b)  A finite forward current")
    with (OUT / "flat_rational.csv").open(encoding="utf-8") as stream:
        data = [{k: float(Fraction(v)) for k, v in r.items()} for r in csv.DictReader(stream) if int(r["m"]) <= 16]
    x = col(data, "m")
    b.semilogy(x, col(data, "current"), "o-", ms=4, lw=1.6, c=sea)
    b.semilogy(x, col(data, "reverse"), "o-", mfc="white", ms=4, lw=1.6, c=orange)
    b.set_ylim(1e-14, 2.4)
    b.set_yticks([1e-12, 1e-8, 1e-4, 1])
    b.set_xticks([1, 4, 8, 12, 16])
    b.set_xlabel("Number of pairs  $m$", labelpad=1)
    b.set_ylabel("Current magnitude", labelpad=1)
    b.text(9., .0015, "Forward", color=sea)
    b.text(2.8, 1.6e-10, "Reverse", color=orange)
    save(fig, "contacts")


def switch():
    fig = plt.figure(figsize=(7.06, 2.45))
    a = fig.add_axes((.071, .2, .39, .651))
    b = fig.add_axes((.576, .2, .403, .651))
    p = json.loads((OUT/"checks.json").read_text(encoding="utf8"))["params"]
    data = [r for r in read("switch") if abs(r["h"]-p["h"]) < 1e-6]
    title(a, "(a)  Two contributions, one mean")
    title(b, "(b)  Fluctuations reveal the change")
    x = col(data, "t")
    for ax in (a, b):
        ax.set_xlabel("Time after swap", labelpad=2)
        ax.set_xlim(0, 1630)
        ax.set_xticks([0, 400, 800, 1200, 1600])
        ax.axvline(96/p["current"], ls=":", lw=1, color=steel)
    a.set_ylabel("Mean heat per unit time", labelpad=2)
    a.set_ylim(-.008, .183)
    a.set_yticks([0., .06, .12, .18])
    a.fill_between(x, 0, col(data, "gateway"), color=sea, alpha=.16, lw=0)
    for k, c, ls in (("side", orange, "--"), ("gateway", sea, "-"), ("total", ink, "-")):
        a.plot(x, col(data, k), color=c, ls=ls, lw=1.8 if k == "total" else 1.5)
    a.text(230, .136, "Combined", color=ink, weight="bold")
    a.text(120, .081, "Path", color=orange)
    a.text(1110, .046, "Core", color=sea)
    a.annotate("", xy=(380, .115), xytext=(291, .092), arrowprops=dict(arrowstyle="->", color=orange))
    a.annotate("", xy=(1240, .113), xytext=(1240, .062), arrowprops=dict(arrowstyle="->", color=sea))
    a.text(836, .158, r"$m/(hv)$", fontsize=8, color=steel)
    b.set_ylabel(r"$\mathrm{d}\,\mathrm{Var}(Q_t)/\mathrm{d}t$", labelpad=1)
    b.set_ylim(.138, .300)
    b.set_yticks([.15, .19, .23, .27])
    b.plot(x, col(data, "noise"), c=ink, lw=1.75)
    for row in read("jump_trials"):
        t = .5*(row["start"]+row["stop"])
        b.errorbar(t, row["mc_variance"], xerr=.5*(row["stop"]-row["start"]),
                   yerr=2*row["se_variance"], color=orange, capsize=2.0, marker="o", markersize=4.0)
    b.text(145, .204, "Travel", color=steel)
    b.text(1180, .226, "Steady", color=steel)
    b.text(54, .275, "12,000 jump traces", color=orange)
    b.text(54, .254, "Master equation", color=ink)
    save(fig, "meters")


def flat():
    fig = plt.figure(figsize=(7.06, 2.41))
    a = fig.add_axes((.077, .197, .397, .647))
    b = fig.add_axes((.583, .197, .397, .647))
    data = read("flat_switch")
    p = json.loads((OUT/"flat_checks.json").read_text(encoding="utf8"))
    x = col(data, "t")
    title(a, "(a)  The mean stays exactly constant")
    title(b, "(b)  Noise records the handover")
    for ax in (a, b):
        ax.set_xlabel("Time after swap", labelpad=1.8)
        ax.set_xlim(0, 3300)
        ax.axvline(p["mean_tip"], ls=":", color=steel, lw=1)
        ax.set_xticks([0, 800, 1600, 2400, 3200])
    a.fill_between(x, 0, col(data, "core"), lw=0, color=sea, alpha=.19)
    a.fill_between(x, col(data, "core"), col(data, "total"), lw=0, color=orange, alpha=.18)
    a.plot(x, col(data, "core"), c=sea, lw=1.5)
    a.plot(x, col(data, "total"), c=ink, lw=1.6)
    a.set_ylim(-.002, .076)
    a.set_yticks([0, .02, .04, .06])
    a.set_ylabel("Mean heat rate", labelpad=2)
    a.text(135, .064, "Combined", weight="bold", color=ink)
    a.text(380, .023, "Side path", color=orange, weight="bold")
    a.text(2150, .023, "Core", color=sea, weight="bold")
    a.text(1730, .064, r"$2m/u_m$", color=steel)
    b.plot(x, col(data, "activity_variance"), color=ink, lw=1.7)
    b.set_ylabel(r"$\mathrm{d}\,\mathrm{Var}(Q_t)/\mathrm{d}t$", labelpad=2)
    b.set_ylim(.045, .159)
    b.set_yticks([.05, .08, .11, .14])
    for r in read("flat_trials"):
        b.errorbar((r["start"]+r["stop"])/2, r["mc_variance"], yerr=2*r["se_variance"],
                   xerr=(r["stop"]-r["start"])/2, color=orange, capsize=2, marker="o", ms=4)
    b.text(85, .142, "12,000 jump traces", color=orange)
    b.text(85, .127, "Master equation", color=ink)
    b.text(330, .067, "Travel", color=steel)
    b.text(2250, .101, "Steady", color=steel)
    save(fig, "flat_meter")


def limits():
    fig = plt.figure(figsize=(7.06, 2.39))
    a = fig.add_axes((.075, .218, .392, .635))
    b = fig.add_axes((.585, .218, .395, .635))
    title(a, "(a)  Equal steady states, different starts")
    title(b, "(b)  A shrinking relative width")
    data = read("switch")
    for h, c, name in ((1, orange, "$h=1$"), (165/229, ink, "$h=h_*$"), (.42, sea, "$h=0.42$")):
        sub = [r for r in data if abs(r["h"]-h) < 1e-6]
        a.plot(col(sub, "t"), col(sub, "total"), lw=1.65, color=c, label=name)
    a.set_xlim(0, 2120)
    a.set_ylim(.048, .23)
    a.set_yticks([.06, .10, .14, .18, .22])
    a.set_xlabel("Time after swap", labelpad=2)
    a.set_ylabel("Combined heat rate", labelpad=2)
    a.legend(loc="upper right", ncol=3, fontsize=7.2, handlelength=1.2, columnspacing=1., handletextpad=.5)
    data = read("profile")
    for m, c in ((32, orange), (128, steel), (1024, sea)):
        sub = [r for r in data if r["m"] == m]
        b.plot(col(sub, "x"), col(sub, "cdf")-col(sub, "gaussian"), lw=1.55, c=c, label=f"{m}")
    b.set_xlim(-3.5, 3.5)
    b.set_ylim(-.022, .08)
    b.set_yticks([-.02, 0, .02, .04, .06])
    b.set_xlabel(r"Scaled time  $(t-m/v)/\sqrt{mV}$", labelpad=2)
    b.set_ylabel(r"Tip passage CDF $-\ \Phi$", labelpad=2)
    b.legend(loc="upper right", fontsize=7.3, handlelength=1.1, title="$m$", title_fontsize=7.6)
    save(fig, "profiles")


if __name__ == "__main__":
    draw()
    switch()
    limits()
    flat()
