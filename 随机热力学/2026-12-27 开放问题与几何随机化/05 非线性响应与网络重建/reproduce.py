"""Numerical companion to 'Hidden dissipation from the mixed response of one current'.

Python >= 3.10. All calculations use a CPU. Run from any directory.
python reproduce.py                # deterministic tables, simulations and both figures
python reproduce.py --quick        # smaller Monte Carlo sample and graph audit
python reproduce.py --output PATH  # leave the bundled results untouched

The only measured variables in the reconstructions are steady scalar currents.
Exact probabilities and rates are used to generate data and to score estimators.
"""
from __future__ import annotations

import argparse
import csv
import math
import os
import platform
from pathlib import Path

for _var in ("MKL_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_var] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle
import mpmath as mp
import networkx as nx
import numpy as np
from scipy.stats import poisson
import scipy

HERE = Path(__file__).resolve().parent
SEED = 62027125


def write_table(out, filename, rows):
    with (out / filename).open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def matrix(n, edges, k):
    """Off-diagonal rates. k has one pair per oriented representative."""
    a = np.zeros((n, n), dtype=float)
    for (i, j), (x, y) in zip(edges, np.reshape(k, (-1, 2)), strict=True):
        a[i, j], a[j, i] = x, y
    return a


def generator(a):
    return a - np.diag(a.sum(axis=1))


def stationary(a):
    m = generator(a).T.copy()
    m[-1, :] = 1
    b = np.zeros(len(a))
    b[-1] = 1
    return np.linalg.solve(m, b)


def sensor(n, x=0, y=1):
    c = np.zeros((n, n))
    c[x, y], c[y, x] = 1.0, -1.0
    return c


def current(a, c):
    return float(stationary(a) @ (a*c).sum(axis=1))


def dissipation(a):
    flows = stationary(a)[:, None]*a
    m = np.triu(a > 0, 1)
    x, y = flows[m], flows.T[m]
    return float(np.sum((x-y)*np.log(x/y)))


def perturbed(a, edges, s, r):
    w = a.copy()
    for (i, j), z in zip(edges, s, strict=True):
        w[i, j] *= z
        w[j, i] *= z
    return r[:, None]*w


def corrector(a, c):
    pi = stationary(a)
    j = pi @ (a*c).sum(axis=1)
    m = generator(a) - np.ones((len(a), 1))*pi
    h = np.linalg.solve(m, j - (a*c).sum(axis=1))
    chi = c + h[None, :] - h[:, None]
    return pi, j, chi


def gradients(a, c):
    """Exact derivatives of scalar steady current w.r.t. log off-diagonal rates."""
    pi, j, chi = corrector(a, c)
    return pi[:, None]*a*chi


def five(u, v):
    """State order x,y,a,b,c. Time is measured in units of the slow visible rate."""
    a = np.zeros((5, 5))
    a[0, 1], a[1, 0] = 4, 1
    for i, k in [(2, 3), (3, 4), (4, 2)]:
        a[1, i], a[i, 1] = 4/3, 1
        a[i, 0], a[0, i] = 4, 1/3
        a[i, k], a[k, i] = u, v
    return a


def protocols(u, v, eps=4.0, tau=.8):
    """First scale the gate y<->a. Apply one of two reciprocal row controls."""
    a = five(u, v)
    a[1, 2] *= 1+eps
    a[2, 1] *= 1+eps
    f = np.array([[0, 0, 0, 1, -1], [0, 0, 0, -1, 1]])
    assert np.all(1 + tau*f > 0)
    return a[None, :, :]/(1+tau*f[:, :, None])


def invert_two(readings, eps=4., tau=.8):
    """Only two current readings. No access to unobserved occupations."""
    jp, jm = np.asarray(readings)
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        j = 2*jp*jm/(jp+jm)
        y = (jm-jp)/(tau*(jp+jm))
        F = 3*(j-1)
        x = 1.5 - j - 1.5*F/eps
        d = x*x + .75*y*y
        A, diff = F*x/d, F*y/d
        u = (A-5)/3 + .5*diff
        v = (A-5)/3 - .5*diff
        sig = np.where((u > 0) & (v > 0), 3*np.log(4) + diff*np.log(u/v)/3, np.nan)
    return np.array([u, v, sig])


def count_law(a, duration, tol=1e-23):
    """Distribution of N_xy-N_yx for a stationary window, by uniformization.

    A Poisson tail below tol is omitted, then probabilities are normalized.
    The only count increments are on x<->y. All recursion terms are nonnegative.
    """
    omega = 1.001*np.max(a.sum(axis=1))
    mean = omega*duration
    k_max = int(np.ceil(mean))
    while poisson.sf(k_max, mean) > tol:
        k_max += 1
    P = np.eye(len(a)) + generator(a)/omega
    p01, p10 = P[0, 1], P[1, 0]
    P[0, 1] = P[1, 0] = 0
    assert P.min() >= 0
    counts = np.arange(-k_max, k_max+1)
    mass = np.zeros((len(counts), len(a)))
    mass[k_max] = stationary(a)
    weights = poisson.pmf(np.arange(k_max+1), mean)
    out = weights[0]*mass.sum(axis=1)
    for weight in weights[1:]:
        next_mass = mass @ P
        next_mass[1:, 1] += mass[:-1, 0]*p01
        next_mass[:-1, 0] += mass[1:, 1]*p10
        mass = next_mass
        out += weight*mass.sum(axis=1)
    norm_err = abs(out.sum()-1)
    assert norm_err < 2e-12
    order = np.argsort(out)
    p, counts = out[order]/out.sum(), counts[order]
    mean_err = abs(p @ counts/duration - current(a, sensor(len(a))))
    assert mean_err < 1e-12
    return counts, p, float(poisson.sf(k_max, mean)), norm_err, mean_err


def simulate(out, nrep=4000):
    """Independent repeated stationary windows. No Gaussian noise assumption."""
    rng = np.random.default_rng(SEED)
    rows, diagnostics = [], []
    duration, eps, tau = 5., 4., .8
    for u, v in ((4., 1.), (3.2, .2)):
        sig = dissipation(five(u, v))
        W = protocols(u, v, eps, tau)
        laws = [count_law(w, duration) for w in W]
        for pidx, (counts, p, tail, renorm, err) in enumerate(laws):
            diagnostics.append(dict(u=u, v=v, protocol=pidx,
                duration=duration, mean_rate=p@counts/duration,
                variance_count=p@(counts-p@counts)**2, max_count=counts.max(),
                omitted_poisson_tail=tail, norm_defect=renorm, mean_error=err))
        for nwin in (1000, 3000, 10000, 30000, 100000, 300000, 1000000,
                     3000000):
            Y = []
            for counts, p, *_ in laws:
                # Marginal law of the sum of nwin independent counts.
                keep = p > 0
                Y.append(rng.multinomial(nwin, p[keep], size=nrep) @ counts[keep]
                         / (nwin*duration))
            uhat, vhat, shat = invert_two(Y, eps, tau)
            good = np.isfinite(shat)
            err = abs(shat/sig-1)
            rows.append(dict(u=u, v=v, sigma=sig, duration=duration,
                nwin_per_setting=nwin, total_time=2*duration*nwin, replicates=nrep,
                valid_frac=np.mean(good), sigma_10pct=np.mean(good & (err <= .1)),
                both_rates_10pct=np.mean(good & (abs(uhat/u-1) <= .1) &
                                              (abs(vhat/v-1) <= .1)),
                median_sigma_error_if_valid=np.median(err[good]) if np.any(good) else np.nan))
    write_table(out, "count_law.csv", diagnostics)
    write_table(out, "sampling.csv", rows)
    return rows


def five_checks(out):
    rows = []
    c = sensor(5)
    first = gradients(five(4., 1.), c)
    for v in np.geomspace(1e-5, 10, 121):
        u = v + 3
        a = five(u, v)
        jp, jm = [current(w, c) for w in protocols(u, v)]
        u0, v0, sig0 = invert_two([jp, jm])
        sigma = 3*np.log(4) + np.log(u/v)
        g = gradients(a, c)
        err = np.max(abs(g-first))
        assert max(abs(current(a, c)-1), err, abs(dissipation(a)-sigma)) < 1e-12
        assert max(abs(u0-u), abs(v0-v)) < 1e-10
        assert abs(sig0-sigma) < 1e-7
        rows.append(dict(u=u, v=v, visible=3*np.log(4), total=sigma,
            first_gradient_error=err, gate=2*jp*jm/(jp+jm), plus=jp, minus=jm,
            u_error=u0-u, v_error=v0-v, sigma_error=sig0-sigma))
    write_table(out, "hidden_ring.csv", rows)
    return rows


def linear_design(n, edges, c, barriers, currents, tau):
    """Assemble current-only balance equations. No true rates enter this routine.

    Each row of currents contains the reading at fixed barriers without a well
    change, followed by n-1 readings with one reciprocal row factor 1+tau.
    A row index of the balance matrix is a state, not a directed transition.
    """
    m = len(edges)
    if np.any(currents == 0):
        raise ValueError("A stalling setting cannot be inverted. Choose a different design.")
    pi_first = (currents[:, :1]/currents[:, 1:]-1)/tau
    pi = np.column_stack((pi_first, 1-pi_first.sum(axis=1)))
    starts = np.asarray(edges).reshape(-1)
    ends = np.asarray(edges)[:, ::-1].reshape(-1)
    b = np.eye(n)[ends] - np.eye(n)[starts]
    rows = np.column_stack((b[:, :-1], c[starts, ends])).T
    coeffs = np.repeat(barriers, 2, axis=1)*pi[:, starts]
    M = (rows[None, :, :]*coeffs[:, None, :]).reshape(-1, 2*m)
    rhs = np.zeros((len(barriers), n))
    rhs[:, -1] = currents[:, 0]
    return M, rhs.ravel(), pi


def read_design(a, edges, c, barriers, tau):
    n = len(a)
    weights = 1/(1+tau*np.vstack((np.zeros(n), np.eye(n)[:-1])))
    return np.array([[current(perturbed(a, edges, s, r), c) for r in weights]
                     for s in barriers])


def invert_design(n, edges, c, barriers, currents, tau):
    M, b, _ = linear_design(n, edges, c, barriers, currents, tau)
    k, _, rank, sv = np.linalg.lstsq(M, b, rcond=None)
    return k, rank, sv[0]/sv[-1]


def graph_checks(out, quick=False):
    """Atlas sweep. One independently sampled, fixed parameter draw per graph."""
    rng = np.random.default_rng(SEED+1)
    rows = []
    for gindex, g in enumerate(nx.graph_atlas_g()):
        n, m = len(g), g.number_of_edges()
        if not (3 <= n <= (5 if quick else 7)) or not nx.is_biconnected(g):
            continue
        edges = sorted(map(tuple, g.edges()))
        c = sensor(n, *edges[0])
        k = np.exp(rng.uniform(-1, 1, 2*m))
        a = matrix(n, edges, k)
        L = 2*max(dict(g.degree()).values())-1
        s = np.exp(rng.uniform(-1.2, 1.2, (L, m)))
        Y = read_design(a, edges, c, s, .9)
        khat, rank, cond = invert_design(n, edges, c, s, Y, .9)
        sig = dissipation(a)
        sighat = dissipation(matrix(n, edges, khat))
        rows.append(dict(graph_index=gindex, n=n, m=m, settings=L*n, rank=rank,
            condition=cond, smallest_reading=np.min(abs(Y)),
            max_relative_rate_error=np.max(abs(khat/k-1)),
            relative_sigma_error=abs(sighat/sig-1)))
    write_table(out, "graph_checks.csv", rows)
    assert all(r["rank"] == 2*r["m"] and r["max_relative_rate_error"] < 1e-6 for r in rows)
    return rows


def unknown_graph_checks(out, quick=False):
    """Candidates include every pair of the n labels. The readout is one real edge."""
    import itertools
    rng = np.random.default_rng(SEED+4)
    rows = []
    for gindex, g in enumerate(nx.graph_atlas_g()):
        n, m = len(g), g.number_of_edges()
        if not (3 <= n <= (5 if quick else 7)) or not nx.is_biconnected(g):
            continue
        candidates = list(itertools.combinations(range(n), 2))
        active = np.repeat(np.array([g.has_edge(*e) for e in candidates]), 2)
        # Choose the monitored edge before the inversion, then keep its identity fixed.
        c = sensor(n, *next(e for e in candidates if g.has_edge(*e)))
        k = np.where(active, np.exp(rng.uniform(-1., 1., len(active))), 0.)
        a = matrix(n, candidates, k)
        L = 2*n-3
        s = np.exp(rng.uniform(-1.2, 1.2, (L, len(candidates))))
        Y = read_design(a, candidates, c, s, .9)
        khat, rank, cond = invert_design(n, candidates, c, s, Y, .9)
        rows.append(dict(graph_index=gindex, n=n, actual_edges=m, candidates=len(candidates),
            settings=L*n, rank=rank, condition=cond, smallest_reading=np.min(abs(Y)),
            max_relative_error_present=np.max(abs(khat[active]/k[active]-1)),
            max_absolute_error_absent=np.max(abs(khat[~active]), initial=0.),
            smallest_present_rate=min(khat[active])))
    write_table(out, "unknown_graph_checks.csv", rows)
    assert all(r["rank"] == 2*r["candidates"] and r["max_relative_error_present"] < 1e-6
               and r["max_absolute_error_absent"] < 1e-6 for r in rows)
    return rows


def example():
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)]
    k = [5., 1., 3., 2., 4., 1., 3., 1., 2., 1.]
    return edges, k


def close_edge(a, c):
    """Effective affinity for c monitoring one edge x->y, cf. Raghu and Neri."""
    x, y = np.argwhere(c == 1)[0]
    closed = a.copy()
    closed[x, y] = closed[y, x] = 0
    pi = stationary(closed)
    return np.log(pi[x]*a[x, y]/(pi[y]*a[y, x]))


def reconstruct_check(out):
    edges, k = example()
    n, m = 4, len(edges)
    c = sensor(n)
    a = matrix(n, edges, k)
    pi, j, chi = corrector(a, c)
    active = np.array([pi[x]*a[x, y]-pi[y]*a[y, x] for x, y in edges])
    assert min(abs(active)) > 1e-4 and min(abs(chi[x, y]) for x, y in edges) > 1e-5
    L = 5
    rng = np.random.default_rng(SEED+2)
    Z = rng.uniform(-1, 1, (L, m))
    h = .5
    s = np.exp(h*Z)
    Y = read_design(a, edges, c, s, h)
    khat, rank, cond = invert_design(n, edges, c, s, Y, h)
    assert rank == 2*m and np.max(abs(khat/k-1)) < 1e-9
    rows = [dict(index=q+1, **{"s%d%d"%e: b for e, b in zip(edges, v, strict=True)},
                 baseline=Y[q, 0], well0=Y[q, 1], well1=Y[q, 2], well2=Y[q, 3])
            for q, v in enumerate(s)]
    write_table(out, "four_state_input.csv", rows)
    # Explicit first-order degeneracy on hidden cycle 1->2->3->1.
    # This cycle has zero reading. The variance is consequently fixed as well.
    z = np.array([d/chi[x, y] for (x, y), d in zip(edges, (0, 1, 1, 0, -1), strict=True)])
    z = np.repeat(z, 2)
    flux = np.array([pi[x]*a[x, y] for pair in edges for x, y in (pair, pair[::-1])])
    if np.min(z) >= 0:
        z *= -1
    end = np.min(-flux[z < 0]/z[z < 0])
    E = []
    for frac in (0., .25, .5, .75, .9, .99, .999, .9999, .99999, .999999, .9999999):
        kk = np.asarray(k) * (1+frac*end*z/flux)
        aa = matrix(n, edges, kk)
        p, jj, ch = corrector(aa, c)
        var = np.sum(p[:, None]*aa*ch*ch)
        d = gradients(aa, c)
        dbar = np.array([d[x, y]+d[y, x] for x, y in edges])
        E.append(dict(fraction=frac, j=jj, variance=var, entropy=dissipation(aa),
            first_response_error=max(np.max(abs(p-pi)),
                                     np.max(abs(dbar-active*np.array([chi[e] for e in edges]))))))
    assert max(r["first_response_error"] for r in E) < 1e-12
    assert np.ptp([r["variance"] for r in E]) < 1e-11
    write_table(out, "first_order_family.csv", E)
    return Z, dict(j=j, pi=pi, J=active, sigma=dissipation(a),
                   effective=j*close_edge(a, c), recovered=khat, condition=cond,
                   recovered_sigma=dissipation(matrix(n, edges, khat)))


def precise_sensitivity(edges, k, s, r, entropy=False):
    """Derivative wrt log rates by the exact Poisson equation at mp precision."""
    n = len(r)
    w = mp.matrix(n)
    c = mp.matrix(n)
    for g, (i, q) in enumerate(edges):
        w[i, q] = k[2*g]*s[g]*r[i]
        w[q, i] = k[2*g+1]*s[g]*r[q]
        if entropy:
            c[i, q] = mp.log(w[i, q]/w[q, i])
            c[q, i] = -c[i, q]
    if not entropy:
        c[0, 1], c[1, 0] = 1, -1
    ones = mp.matrix([1]*n)
    v = mp.matrix([sum(w[i, q]*c[i, q] for q in range(n)) for i in range(n)])
    Q = w.copy()
    for i in range(n):
        Q[i, i] = -sum(w[i, q] for q in range(n))
    # (Q^T - 11^T)pi = -1.
    pi = mp.lu_solve(Q.T-ones*ones.T, -ones)
    j = mp.fdot(pi, v)
    h = mp.lu_solve(Q-ones*pi.T, j*ones-v)
    grad = []
    for pair in edges:
        for i, q in (pair, pair[::-1]):
            y = pi[i]*w[i, q]*(c[i, q]+h[q]-h[i])
            if entropy:
                y += pi[i]*w[i, q]-pi[q]*w[q, i]
            grad.append(y)
    return j, grad


def resolution(out, Z, quick=False):
    """Sensitivity to a small field. Near singularity demands high precision."""
    import itertools
    mp.mp.dps = 75
    edges, k = example()
    m, n, L = len(edges), 4, len(Z)
    k = list(map(mp.mpf, k))
    rng = np.random.default_rng(SEED+3)
    integers = [int(x) for x in rng.integers(-10000000, 10000001, size=m+n)]
    # Sufficient finite noncollision check for the cross-products of two
    # spanning-tree ratios, including all ternary edge exponent vectors.
    projections = [sum(x*y for x, y in zip(d, integers[:m]))-b
                   for d in itertools.product(range(3), repeat=m) for b in integers[m:]]
    assert len(set(projections)) == len(projections)
    a = [mp.mpf(x)/10000000 for x in integers[:m]]
    b = [mp.mpf(x)/10000000 for x in integers[m:]]
    j0, _ = precise_sensitivity(edges, k, [1]*m, [1]*n)
    sig, dsig = precise_sensitivity(edges, k, [1]*m, [1]*n, True)
    target = mp.matrix(dsig)/sig
    rows = []
    for t in (range(0, 16, 5) if quick else range(16)):
        h = mp.power(10, -mp.mpf(t)/5)
        for style in ("mixed", "one_field"):
            M = mp.matrix(n*L, 2*m)
            for l in range(n*L):
                if style == "mixed":
                    z = [mp.mpf(float(x)) for x in Z[l//n]]
                    s = [mp.exp(h*x) for x in z]
                    r = [1/(1+h) if i+1 == l % n else 1 for i in range(n)]
                else:
                    u = h*mp.cos(mp.pi*(l+mp.mpf(".5"))/(n*L))
                    s = [mp.exp(u*x) for x in a]
                    r = [mp.exp(u*x) for x in b]
                _, g = precise_sensitivity(edges, k, s, r)
                for col, x in enumerate(g):
                    M[l, col] = x/abs(j0)
            _, vals, Vt = mp.svd_r(M, full_matrices=False)
            coeff = Vt*target
            amp = mp.sqrt(sum((coeff[i]/vals[i])**2 for i in range(2*m)))
            rows.append(dict(h=float(h), scheme=style, nreadings=n*L,
                             sigma_min=float(vals[2*m-1]), local_amplification=float(amp)))
    write_table(out, "conditioning.csv", rows)
    slopes = {}
    for scheme, power in (("mixed", -2), ("one_field", 1-2*m)):
        sub = [r for r in rows if r["scheme"] == scheme][-4 if not quick else -2:]
        slope = np.polyfit([np.log(r["h"]) for r in sub],
                           [np.log(r["local_amplification"]) for r in sub], 1)[0]
        slopes[scheme] = float(slope)
        assert abs(slope-power) < .1
    return rows, integers, slopes


INK = "#172e46"
TEAL = "#00766c"
RUST = "#b54d23"
STEEL = "#54758c"
PALE = "#eaf4f2"


def configure_plots():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
        "font.size": 8, "axes.labelsize": 8, "axes.titleweight": "bold",
        "axes.titlesize": 8.25, "axes.titlepad": 8, "axes.linewidth": .65,
        "axes.spines.right": False, "axes.spines.top": False,
        "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK,
        "xtick.color": INK, "ytick.color": INK, "xtick.labelsize": 7,
        "ytick.labelsize": 7, "xtick.major.size": 3, "ytick.major.size": 3,
        "xtick.major.width": .65, "ytick.major.width": .65,
        "legend.fontsize": 7.2, "legend.frameon": False,
        "pdf.fonttype": 42, "ps.fonttype": 42,
        "savefig.facecolor": "white",
    })


def savefig(fig, out, name):
    fig.savefig(out / (name+".pdf"), metadata={"CreationDate": None})
    fig.savefig(out / (name+".png"), dpi=240)
    plt.close(fig)


def backdrop(ax):
    ax.grid(axis="y", color="#e3eaee", linewidth=.55)
    ax.set_axisbelow(True)


def nodes(ax, coords, colors):
    for label, (x, y) in coords.items():
        color = colors.get(label, INK)
        ax.add_patch(Circle((x, y), radius=.124, fc="white", ec=color, lw=1.25, zorder=7))
        ax.text(x, y+.006, label, fontsize=9, fontweight="bold", color=color,
                ha="center", va="center", zorder=8)


def edge(ax, p, q, color, lw=1.15, style="<->", rad=0, z=3):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=6.2,
                shrinkA=8, shrinkB=8, connectionstyle=f"arc3,rad={rad}",
                color=color, lw=lw, zorder=z))


def hidden_plot(out, sample, sweep):
    fig = plt.figure(figsize=(7.08, 2.42))
    ax = fig.add_axes([.012, .18, .255, .70])
    ax.set_title("(a)  A single monitored edge", loc="left")
    ax.set(xlim=(-.15, 2.15), ylim=(-.16, 1.91))
    ax.axis("off")
    ax.set_aspect("equal")
    ax.add_patch(FancyBboxPatch((.01, -.10), 1.98, 1.02,
                 boxstyle="round,pad=.025,rounding_size=.1", fc=PALE,
                 ec="#b8dad2", lw=.7))
    coords = {"x": (.24, 1.58), "y": (1.76, 1.58), "a": (1.68, .63),
              "b": (1., .106), "c": (.32, .63)}
    for x in ("x", "y"):
        for y in ("a", "b", "c"):
            edge(ax, coords[x], coords[y], "#9fadb7", .8, z=1)
    edge(ax, coords["x"], coords["y"], INK, 1.7)
    edge(ax, coords["y"], coords["a"], RUST, 1.75, z=4)
    for x, y in ("ab", "bc", "ca"):
        edge(ax, coords[x], coords[y], TEAL, 1.35, z=4)
    nodes(ax, coords, dict(a=RUST, b=TEAL, c=TEAL))
    ax.text(1., 1.69, r"count $x \rightleftarrows y$", fontsize=7.4, ha="center")
    ax.text(1.86, 1.105, "gate", color=RUST, rotation=90, va="center", fontsize=7.5)
    ax.text(1., .443, r"$u, v$", ha="center", va="center", color=TEAL,
            bbox=dict(fc=PALE, ec="none", pad=.6))
    ax.text(.105, .04, "hidden", color=TEAL, fontsize=7.2)
    ax.text(1., -.295, "Opposite well shifts at b and c", ha="center", fontsize=7.1)

    ax = fig.add_axes([.347, .235, .265, .64])
    ax.set_title("(b)  Dissipation at fixed drift", loc="left")
    backdrop(ax)
    v = np.array([r["v"] for r in sweep])
    sig = np.array([r["total"] for r in sweep])
    restored = sig + np.array([r["sigma_error"] for r in sweep])
    ax.semilogx(v, sig, color=TEAL, lw=1.8, label="Total")
    ax.semilogx(v[::12], restored[::12], "o", ms=3.2, mfc="white",
                color=RUST, mew=.95, label="Two readings")
    ax.axhline(3*np.log(4), color=STEEL, ls=(0, (3, 2)), lw=1.2)
    ax.text(1.7e-5, 4.9, "Visible rate", fontsize=7.1, color=STEEL)
    ax.set(xlim=(6e-6, 15), ylim=(2, 18), ylabel="Entropy production rate",
           xlabel=r"Hidden reverse rate $v$  ($u=v+3$)")
    ax.set_xticks([1e-5, 1e-3, 1e-1, 1e1])
    ax.set_yticks([4, 8, 12, 16])
    ax.legend(loc="upper right", handlelength=1.4, borderaxespad=.07)

    ax = fig.add_axes([.714, .235, .27, .64])
    ax.set_title("(c)  Finite counting time", loc="left")
    backdrop(ax)
    for v0, clr, marker in [(1., TEAL, "o"), (.2, RUST, "s")]:
        subset = [r for r in sample if r["v"] == v0]
        t = [r["total_time"] for r in subset]
        y = [r["sigma_10pct"] for r in subset]
        ax.semilogx(t, y, color=clr, marker=marker, ms=3.4, lw=1.45,
                    label=rf"$v={v0:g}$", mew=.6, mec="white")
    ax.set(xlabel="Total observation time", ylabel="Success fraction",
           xlim=(7.2e3, 4.2e7), ylim=(-.025, 1.06))
    ax.set_xticks([1e4, 1e5, 1e6, 1e7])
    ax.set_yticks([0, .25, .5, .75, 1], ["0", ".25", ".50", ".75", "1"])
    ax.legend(loc="lower right", handlelength=1.5)
    savefig(fig, out, "hidden")


def resolution_plot(out, curves):
    fig = plt.figure(figsize=(7.08, 2.46))
    ax = fig.add_axes([.012, .17, .238, .71])
    ax.set_title("(a)  Two coupled cycles", loc="left")
    ax.set(xlim=(-.13, 2.13), ylim=(-.45, 1.84))
    ax.set_aspect("equal")
    ax.axis("off")
    coords = {"0": (.27, 1.49), "1": (1.73, 1.49), "2": (1.73, .03), "3": (.27, .03)}
    for i, j in ("01", "12", "23", "30", "13"):
        edge(ax, coords[i], coords[j], INK if i+j=="01" else TEAL, 1.45)
    nodes(ax, coords, {"2": TEAL, "3": TEAL})
    ax.text(1., 1.61, "5 / 1", ha="center")
    ax.text(1.92, .76, "3 / 2", va="center", rotation=-90, color=TEAL)
    ax.text(1., -.23, "4 / 1", ha="center", color=TEAL)
    ax.text(.08, .76, "3 / 1", va="center", rotation=90, color=TEAL)
    ax.text(.84, .93, "2 / 1", ha="center", va="center", rotation=45, color=TEAL)
    ax.text(1., -.595, r"Observe $0\rightleftarrows 1$ only", ha="center", fontsize=7.2)

    ax = fig.add_axes([.34, .235, .278, .64])
    ax.set_title("(b)  Indistinguishable slopes", loc="left")
    backdrop(ax)
    with (out/"first_order_family.csv").open(encoding="utf-8") as f:
        family = list(csv.DictReader(f))
    x = np.array([1-float(s["fraction"]) for s in family])
    for key, name, col, marker in (("entropy", r"$\sigma$", RUST, "o"),
                  ("j", r"$j$", INK, "s"), ("variance", r"$V$", TEAL, "^")):
        y = np.array([float(s[key]) for s in family])
        ax.semilogx(x, y, lw=1.35, color=col, marker=marker, ms=3.2,
                    mew=.55, mec="white", label=name)
    ax.set(xlim=(2, 5e-8), ylim=(-.2, 7.1), xlabel="Distance to a zero rate",
           ylabel="Rates in fixed time units")
    ax.set_xticks([1, 1e-2, 1e-4, 1e-6])
    ax.set_yticks([0, 2, 4, 6])
    ax.legend(loc="upper left", ncol=3, handlelength=1., handletextpad=.2,
              columnspacing=.5, borderaxespad=.13)

    ax = fig.add_axes([.722, .235, .26, .64])
    ax.set_title("(c)  Small control range", loc="left")
    backdrop(ax)
    for sch, name, clr in (("mixed", "Mixed", TEAL), ("one_field", "One field", RUST)):
        rows = [q for q in curves if q["scheme"] == sch]
        x = np.array([q["h"] for q in rows])
        y = np.array([q["local_amplification"] for q in rows])
        ax.loglog(x, y, color=clr, lw=1.45, marker="o", ms=3.,
                  label=name, mew=.5, mec="white")
    ax.text(.013, 2e28, r"$h^{-9}$", color=RUST, fontsize=8)
    ax.text(.004, 2e7, r"$h^{-2}$", color=TEAL, fontsize=8)
    ax.set(xlim=(.00072, 1.5), ylim=(1, 1e36), xlabel=r"Control amplitude $h$",
           ylabel="Error amplification")
    ax.set_xticks([1e-3, 1e-2, .1, 1])
    ax.set_yticks([1, 1e8, 1e16, 1e24, 1e32])
    ax.legend(loc="upper right", handlelength=1.2, borderaxespad=.15)
    savefig(fig, out, "resolution")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--output", type=Path,
                   help="all numerical outputs, relative to current directory if not absolute")
    args = p.parse_args()
    out = args.output or HERE/("quick" if args.quick else "results")
    out.mkdir(exist_ok=True, parents=True)
    configure_plots()
    sweep = five_checks(out)
    print("Five-state inversion verified.", flush=True)
    sample = simulate(out, 500 if args.quick else 4000)
    hidden_plot(out, sample, sweep)
    print("Stationary count simulation completed.", flush=True)
    Z, summary = reconstruct_check(out)
    curves, integers, slopes = resolution(out, Z, args.quick)
    resolution_plot(out, curves)
    print("Local response and conditioning evaluated.", flush=True)
    atlas = graph_checks(out, args.quick)
    unknown = unknown_graph_checks(out, args.quick)
    lines = [
        "Run mode: " + ("quick" if args.quick else "full"),
        f"Seeds: {SEED} to {SEED+4}. CPU, 1 BLAS thread.",
        f"Python {platform.python_version()}, numpy {np.__version__}, scipy {scipy.__version__}, "
        f"matplotlib {matplotlib.__version__}, networkx {nx.__version__}, mpmath {mp.__version__}",
        "Four-state network in oriented edge order 01,12,23,30,13",
        *[f"  {k}: {v}" for k, v in summary.items()],
        f"  one-field lever arms (multiply by 1e-7, first edges, then nodes): {integers}",
        f"  measured log-log slopes at small h: {slopes}",
        f"  atlas graphs with full rank: {len(atlas)} of {len(atlas)}",
        f"  worst relative error in a directed rate: {max(r['max_relative_rate_error'] for r in atlas):.4e}",
        f"  worst relative error in entropy: {max(r['relative_sigma_error'] for r in atlas):.4e}",
        f"  largest 2-norm condition number of the linear system: {max(r['condition'] for r in atlas):.5g}",
        f"  complete candidate sets with full rank: {len(unknown)} of {len(unknown)}",
        f"  maximum relative error for present directed rates: {max(r['max_relative_error_present'] for r in unknown):.5g}",
        f"  maximum absolute error for absent directed rates: {max(r['max_absolute_error_absent'] for r in unknown):.5g}",
        "Five-state model, u=4, v=1",
        *[f"  {k}: {v}" for k, v in sweep[-21].items()],
        "The count_law file reports an analytic Poisson truncation bound and",
        "floating-point normalization and mean checks. Invalid estimates count as failures."
    ]
    (out/"verification.txt").write_text("\n".join(lines)+"\n", encoding="utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
