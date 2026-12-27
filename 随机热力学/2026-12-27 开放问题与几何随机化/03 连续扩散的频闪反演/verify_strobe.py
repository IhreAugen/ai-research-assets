"""CPU checks for 'Symmetry and dissipation in stroboscopically observed diffusions'.

Run with Python >=3.11, NumPy, SciPy and Matplotlib. Outputs go beside this
script. The two simulation figures use exact wrapped Brownian increments.
Fourier sections below are finite Galerkin checks, not Markov discretizations
and not substitutes for the continuum proof. No network or GPU is used.
"""
from __future__ import annotations

import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "4"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
import json
from pathlib import Path
import sys
import numpy as np
import scipy as sp
from scipy.linalg import expm, schur, norm
from scipy.linalg.lapack import ztrexc
from scipy.special import ndtr
from scipy.spatial.transform import Rotation
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter, FuncFormatter

OUT = Path(__file__).resolve().parent
SEED = 260127
Q = 0.7                         # D T (dimensionless)
NAVY, TEAL, RUST, GOLD = "#153C67", "#00817C", "#AB3F37", "#BE7514"
INK, MUTED = "#172737", "#51677B"
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 7.6,
    "mathtext.fontset": "dejavusans", "axes.labelsize": 7.7,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": .65, "axes.edgecolor": MUTED,
    "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": MUTED, "ytick.color": MUTED,
    "xtick.labelsize": 6.7, "ytick.labelsize": 6.7,
    "xtick.major.size": 2.5, "ytick.major.size": 2.5,
    "xtick.major.width": .55, "ytick.major.width": .55,
    "lines.linewidth": 1.55, "lines.solid_capstyle": "round",
    "legend.frameon": False, "legend.fontsize": 6.6,
    "pdf.fonttype": 42, "savefig.facecolor": "white",
})


def save(fig, name):
    fig.savefig(OUT / (name + ".pdf"), metadata={"CreationDate": None,
                "ModDate": None, "Creator": "verify_strobe.py"})
    fig.savefig(OUT / (name + ".png"), dpi=270)
    plt.close(fig)


def wrap(z):
    return (z + np.pi) % (2 * np.pi) - np.pi


def ring_sampled(phi, q, points=2048):
    # A symmetric KL sum avoids cancellation at the reversible phases.
    z = np.arange(points) * (2 * np.pi / points) - np.pi
    images = 2 * np.pi * np.arange(-4, 5)
    def density(a):
        u = wrap(z - a)
        p = np.exp(-(u[:, None] + images) ** 2 / (4 * q)).sum(axis=1)
        return p / p.sum()
    p, r = density(phi), density(-phi)
    return .5 * np.dot(p - r, np.log(p / r))


def two_bounds(q):
    c = np.exp(-q)
    return 4 * np.sqrt(c) * np.arctanh(np.sqrt(c)), 8 * c**2 / (1 - c**2)


def plot_turns():
    phase = np.linspace(0, 2 * np.pi, 401)
    minimum = wrap(phase)**2 / Q
    observed = np.array([ring_sampled(p, Q) for p in phase])
    assert np.min(observed) >= -1e-14
    assert np.max(observed - minimum) < 1e-10
    assert np.max(observed[::200]) < 1e-14
    q = np.geomspace(.015, 7, 400)
    lb1, lb2 = two_bounds(q)
    exact = np.pi**2 / q
    assert np.all(np.maximum(lb1, lb2) < exact)
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.95, 2.02))
    fig.subplots_adjust(left=.08, bottom=.228, right=.977, top=.921, wspace=.302)
    for ax in (a, b):
        ax.grid(axis="y", linewidth=.5, color="#E1E8EC")
        ax.set_axisbelow(True)
    a.plot(phase / np.pi, minimum, color=NAVY, label="Minimum compatible cost")
    a.plot(phase / np.pi, observed, color=TEAL, label="Sampled cost")
    a.fill_between(phase / np.pi, minimum, observed, color=NAVY, alpha=.075)
    a.scatter([1., 2.], [np.pi**2 / Q, 0], s=15, color=NAVY, zorder=3)
    a.scatter([1.], [0], s=15, color=TEAL, zorder=4)
    a.text(1.09, 13.2, r"$\pi^2/(DT)$", fontsize=7.3, color=NAVY)
    a.text(.035, .81, "Minimum\ncompatible", transform=a.transAxes,
           color=NAVY, fontsize=7.1, va="center")
    a.annotate("", xy=(.67, 6.32), xytext=(.42, 10.0),
               arrowprops={"arrowstyle": "-", "lw": .7, "color": NAVY})
    a.text(.82, 4.6, "Sampled", fontsize=7, color=TEAL)
    a.annotate("", xy=(.93, ring_sampled(.93*np.pi,Q)+.12),
               xytext=(.96, 4.48), arrowprops={"arrowstyle":"-", "lw":.7,
               "color":TEAL})
    a.set(xlim=(-.025, 2.035), ylim=(-.65, 15.8), xticks=np.arange(0, 2.1, .5),
          yticks=[0, 5, 10, 15], xlabel=r"Drift angle per frame  $uT/\pi$",
          ylabel=r"Entropy per frame")
    a.text(-.165, 1.01, "(a)", transform=a.transAxes, fontweight="bold")
    b.set_xscale("log")
    b.plot(q, lb1 / exact, color=GOLD, label="Midpoint bound")
    b.plot(q, lb2 / exact, color=RUST, label="Energy bound")
    b.axhline(4/np.pi**2, lw=.8, linestyle=(0,(3,3)), color=MUTED, zorder=0)
    b.text(6.4,.425,r"$4/\pi^2$",ha="right",color=MUTED,fontsize=7)
    b.set(xlim=(q.min(),q.max()), ylim=(0,.475), xticks=[.02,.1, .5, 2, 6],
          yticks=[0,.1,.2,.3,.4], xlabel=r"Diffusion during a half-turn  $DT$",
          ylabel="Bound / minimum")
    b.xaxis.set_major_formatter(FuncFormatter(lambda x,_: f"{x:g}"))
    b.minorticks_off()
    b.text(-.165, 1.01, "(b)", transform=b.transAxes, fontweight="bold")
    b.annotate("Energy", xy=(.12, np.interp(.12,q,lb2/exact)), xytext=(.025,.20),
               color=RUST,fontsize=7,arrowprops={"arrowstyle":"-","color":RUST,
               "lw":.7})
    b.annotate("Midpoint", xy=( .59,np.interp(.59,q,lb1/exact)),
               xytext=(.26,.045), color=GOLD, fontsize=7,
               arrowprops={"arrowstyle":"-","color":GOLD,"lw":.7})
    save(fig, "turns")
    first, second = two_bounds(Q)
    return dict(sigma_min_T=float(np.pi**2/Q),
                sigma_observed_T_halfturn=float(observed[200]),
                c=float(np.exp(-Q)), midpoint_bound=float(first),
                energy_bound=float(second), quadrature_check=float(
                    abs(ring_sampled(.41*np.pi,Q)-ring_sampled(.41*np.pi,Q,4096))))


def jitter_curve(rng, b, trials=3200, hypotheses=9, true_index=4):
    # T = 1, D = Q. Consecutive aliases have velocities 2*pi*j.
    sizes = np.unique(np.rint(np.geomspace(4, 4.8/b**2, 26)).astype(int))
    errors = np.zeros_like(sizes)
    for start in range(0, trials, 80):
        rows = min(80, trials-start)
        delta = rng.uniform(-b,b,size=(rows,sizes[-1]))
        noise = rng.standard_normal(size=delta.shape) * np.sqrt(2*Q*(1+delta))
        # Subtract the true deterministic angle. The 2*pi integer terms drop.
        score = np.empty((hypotheses,rows,len(sizes)))
        for j in range(hypotheses):
            phase = noise + 2*np.pi*(true_index-j)*delta
            score[j,:,:] = np.cumsum(np.cos(phase), axis=1)[:,sizes-1]
        errors += (score.argmax(axis=0) != true_index).sum(axis=0)
    return dict(halfwidth_fraction=b, trials=trials, hypotheses=hypotheses,
                true_index=true_index, lengths=sizes.tolist(), errors=errors.tolist())


def plot_jitter():
    rng = np.random.default_rng(SEED)
    fig, axes = plt.subplots(1, 2, figsize=(6.95, 2.02))
    fig.subplots_adjust(left=.08, bottom=.228, right=.977, top=.921, wspace=.302)
    results = []
    for b, col, symbol in zip([.03,.06,.12,.24],[NAVY,TEAL,GOLD,RUST],"os^D"):
        result = jitter_curve(rng,b)
        x = np.array(result["lengths"])
        p = np.array(result["errors"])/result["trials"]
        yerr = 2. * np.sqrt(p*(1-p)/result["trials"])
        for ax, horizontal in zip(axes,[x,x*b**2]):
            ax.errorbar(horizontal,p,yerr=yerr,color=col,fmt=symbol+"-",
                        markerfacecolor="white",markersize=2.95,
                        markeredgewidth=.8,linewidth=1.,elinewidth=.55,
                        label=f"{b:g}")
        results.append(result)
    for ax, label, name in zip(axes,["(a)","(b)"],
               [r"Recorded transitions  $N$", r"Rescaled count  $N(a/T)^2$"]):
        ax.set_xscale("log")
        ax.grid(axis="y", linewidth=.5,color="#E1E8EC")
        ax.set_axisbelow(True)
        ax.set(ylim=(-.02,.96), yticks=np.arange(0,1,.2), xlabel=name,
               ylabel="Error probability")
        ax.text(-.165,1.01,label,transform=ax.transAxes,fontweight="bold")
    axes[0].set(xlim=(3.2,6900),xticks=[5,20,100,500,2500])
    axes[0].xaxis.set_major_formatter(ScalarFormatter())
    axes[0].minorticks_off()
    leg = axes[0].legend(loc="upper right",title=r"$a/T$",ncol=2,
        handlelength=1.7,borderaxespad=.15,columnspacing=.7,handletextpad=.32,
        title_fontsize=7)
    axes[1].set(xlim=(.003,6),xticks=[.005,.02,.1,.5,2,5])
    axes[1].xaxis.set_major_formatter(FuncFormatter(lambda x,_:f"{x:g}"))
    axes[1].minorticks_off()
    x=np.geomspace(.003,5.5,300)
    variance=(1-np.exp(-4*Q))/6
    limit=2*ndtr(-np.pi*np.exp(-Q)*np.sqrt(x)/(3*np.sqrt(variance)))
    line, = axes[1].plot(x,limit,color=INK,linewidth=1.,linestyle=(0,(3.,2.)),
                 label="Small-jitter limit",zorder=5)
    axes[1].legend(handles=[line], loc="upper right",fontsize=6.6)
    save(fig,"jitter")
    return results


def ou_counterexample():
    # Same K_T for different elliptic tensors on the noncompact plane.
    gamma,T = 1.25, .9
    J = np.array([[0,-1],[1,0]], dtype=float)
    checks = []
    for eta in (0.,.68,1.22):
        D = np.diag([gamma+eta, gamma-eta])
        omega = np.sqrt(eta**2 + (np.pi/T)**2)
        B = -D + omega*J
        P = expm(T*B)
        err = norm(P+np.exp(-gamma*T)*np.eye(2))
        assert err < 3e-14
        checks.append(dict(eta=eta, propagator_error=float(err),
                     sigma=float(omega**2*np.trace(np.linalg.inv(D)))))
    return checks


def sphere_check():
    # SO(3) with unknown rotation axes. Compare integrated matrix distances
    # with the doubly stochastic sinc expression of the timing theorem.
    rng = np.random.default_rng(SEED+1)
    s,w = np.polynomial.legendre.leggauss(140)
    worst = 0.
    for n,m,b in [(1,3,.12),(2,2,.23),(0,4,.003),(3,5,.41)]:
        u = rng.standard_normal((2,3))
        x,y = u/np.linalg.norm(u,axis=1)[:,None]*np.array([n,m])[:,None]*2*np.pi
        rx = Rotation.from_rotvec((s*b)[:,None]*x[None,:]).as_matrix()
        ry = Rotation.from_rotvec((s*b)[:,None]*y[None,:]).as_matrix()
        integral = np.dot(w,((rx-ry)**2).sum(axis=(1,2)))/2
        def frequencies(a):
            j,k,l=a
            skew=np.array([[0,-l,k],[l,0,-j],[-k,j,0]],dtype=float)
            return np.linalg.eigh(-1j*skew)
        ax,U=frequencies(x)
        ay,V=frequencies(y)
        weight = abs(U.conj().T@V)**2
        exact = 2*np.sum(weight*(1-np.sinc(b*(ax[:,None]-ay)/np.pi)))
        worst = max(worst,abs(exact-integral))
    assert worst<5e-12
    return float(worst)


def timing_efficiency():
    z=np.linspace(-np.pi,np.pi,4096,endpoint=False)
    u=z[:,None]+2*np.pi*np.arange(-4,5)
    weight=np.exp(-u**2/(4*Q))
    density=weight.sum(axis=1)
    score=((-u/(2*Q))*weight).sum(axis=1)/density
    fisher=np.dot(density,score**2)/density.sum()
    cosine=2*np.exp(-2*Q)/(1-np.exp(-4*Q))
    assert 0<cosine<=fisher+1e-12
    return dict(wrapped_fisher=float(fisher), cosine_information=float(cosine),
                relative_efficiency=float(cosine/fisher))


def fourier_generator(J, D, u, eps):
    # Fourier section: columns are inputs exp(i*(k*x + l*y)).
    side=2*J+1
    k,l=np.meshgrid(np.arange(-J,J+1),np.arange(-J,J+1),indexing="ij")
    x,y=k.ravel(),l.ravel()
    energy=D[0,0]*x*x+2*D[0,1]*x*y+D[1,1]*y*y
    L=np.diag(-energy+1j*(u[0]*x+u[1]*y))
    for source,(i,j) in enumerate(zip(x,y)):
        for sign in (-1,1):
            if abs(j+sign)<=J:
                L[source+sign,source]+=sign*eps*i/2.
            if abs(i+sign)<=J:
                L[source+sign*side,source]+=sign*eps*j/2.
    assert norm((L + L.conj().T)/2 + np.diag(energy)) < 1e-11
    return L,energy


def ordered_schur(K):
    # LAPACK ztrexc reorders the Schur basis while keeping it orthonormal.
    R,U=schur(K, output='complex')
    for j in range(len(K)):
        i=j+int(np.argmax(abs(np.diag(R)[j:])))
        if i!=j:
            R,U,info=ztrexc(R,U,i+1,j+1,wantq=1,overwrite_a=1,overwrite_q=1)
            if info!=0: raise ArithmeticError(f"Schur reordering returned {info}")
    err=norm(K@U-U@R)/norm(K)
    assert err<1e-10
    return np.abs(np.diag(R)), U,float(err)


def heat_trace_trial(J):
    D=np.array([[1.,.17],[.17,.82]])
    T=.042
    s=(2.8/J)**2
    eps=.85
    L,energy=fourier_generator(J,D,(2.,.73),eps)
    K=expm(T*L)
    not_normal=norm(K@K.conj().T-K.conj().T@K)/norm(K)**2
    assert not_normal>1e-8
    moduli,U,err=ordered_schur(K)
    C=(U*moduli**(s/T))@U.conj().T
    Q=np.diag(np.exp(-s*energy))
    deficit=float(np.sum(np.exp(-2*s*energy))-np.trace(expm(2*s*L)).real)
    hs=float(norm(C-Q)**2)
    assert hs<=deficit+1e-8
    # Fourier probe exp(i*m dot(y-x)) on a torus. A simultaneous shift of
    # row/column indices gives the square-kernel integral by Parseval.
    side=2*J+1
    coeff=C.reshape((side,)*4)
    m=round(1./np.sqrt(s))
    def probe(i,j):
        z=coeff[i:,j:,i:,j:]
        y=coeff[:side-i,:side-j,:side-i,:side-j]
        corr=np.vdot(y,z).real/norm(C)**2
        if corr<=0: raise ArithmeticError("probe outside resolved regime")
        return -2*np.log(corr)/(m*m*s)
    d1=probe(m,0)
    d2=probe(0,m)
    d12=.5*(probe(m,m)-d1-d2)
    reconstructed=np.array([[d1,d12],[d12,d2]])
    return dict(J=J, matrix_shape=K.shape, lag=T, auxiliary_s=s, wavenumber=m,
                true_D=D.tolist(), reconstructed_D=reconstructed.tolist(),
                D_frobenius_error=float(norm(reconstructed-D)),
                smallest_modulus=float(np.min(moduli)), schur_error=err,
                nonnormality=float(not_normal), hs_error_squared=hs,
                trace_deficit=deficit, hs_to_trace_ratio=hs/deficit)


def symmetry_breaking():
    T=.75
    J=4
    D=np.eye(2)
    L0,_=fourier_generator(J,D,(0.,0.),0.)
    K0=expm(T*L0)
    rows=[]
    for epsilon in [0.,.2,.1,.05,.025]:
        for n in [1,5,20]:
            u=2*np.pi*n/T
            L,_=fourier_generator(J,D,(u,0.),epsilon)
            difference=float(norm(expm(T*L)-K0)/norm(K0))
            if epsilon==0: assert difference<1e-12
            rows.append(dict(n=n,epsilon=epsilon,
                       sampled_galerkin_relative_hs=difference,
                       exact_rate=u*u+epsilon*epsilon))
    return rows


def main():
    report=dict(python=sys.version.split()[0],numpy=np.__version__,
                scipy=sp.__version__,matplotlib=mpl.__version__,seed=SEED,
                cpu_thread_limit=4,DT=Q)
    report['ring']=plot_turns()
    report['sphere_sinc_max_error']=sphere_check()
    report['noncompact_plane']=ou_counterexample()
    report['symmetry_breaking']=symmetry_breaking()
    report['heat_trace']=[]
    for J in [7,10,13]:
        entry=heat_trace_trial(J)
        report['heat_trace'].append(entry)
        print('Fourier',J,'tensor error',entry['D_frobenius_error'],
              'HS/trace',entry['hs_to_trace_ratio'],flush=True)
    report['timing_efficiency']=timing_efficiency()
    report['timing']=plot_jitter()
    (OUT/'strobe_checks.json').write_text(json.dumps(report,indent=2)+'\n',
                                          encoding='utf-8')
    print('Done. Exact formulas, finite Fourier checks and simulations completed.')


if __name__=='__main__':
    main()
