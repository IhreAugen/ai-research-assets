"""Reproduce the analytic examples and figures of the renewal manuscript.

Python 3.10+, NumPy, SciPy, mpmath, matplotlib. No remote data required.
The discrete meshes give feasible values. They are not certified optima.
Run symbolic.py for the algebra and verify_witness.py for exact certificates.
"""
import os
from pathlib import Path

for var in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "2"
os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
os.environ["MPLBACKEND"] = "Agg"
HERE = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", str(HERE / ".mpl-cache"))

import csv
import json
import math
import sys

import matplotlib as mpl
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np
import scipy
from scipy.linalg import solveh_banded
from scipy.special import beta as beta_fn, betainc, betaincinv

mp.mp.dps = 85
mpf = mp.mpf


def require(check, detail):
    if not check:
        raise ValueError(detail)


def coeff(h):
    """Dimensionless weak-drive coefficients, with h fixed."""
    h = float(h)
    require(h > 0, "h must be positive")
    b = (3 - h) / (3 * (1 + h))
    c0 = 4 / 3 + 16 / (3 * h**3)
    gamma = (1 + 1 / h)**4
    k = b / (1 + 2 * h / (3 * math.sqrt(1 + h))) if h < 3 else 0.0
    g3 = h * ((1 - math.sqrt(h / 3)) / (1 + h))**2 if h < 3 else 0.0
    ginf = 4 * h * k**2 / 3
    ans = dict(h=h, A=4 * (1 + 1 / h), C=c0, Gamma=gamma, beta=b,
               kappa=k, G3=g3, Ginf=ginf, F4_3=c0-gamma*g3,
               F4_inf=c0-gamma*ginf)
    if k:
        lam = 1 / k - 1
        alpha = h / (lam - 2 * h)
        B = math.sqrt(lam / (lam - 2 * h))
        M0 = h * B / (2 * alpha * beta_fn(.5, alpha))
        integral = B * M0**(1/3) * beta_fn(.5, 1 + alpha/3)
        ans.update(lam=lam, alpha=alpha, B=B, M0=M0,
                   K=k*k/3 * integral**3)
    return {key: float(val) for key, val in ans.items()}


def jacobi_mesh(h, m, regularization=0.0):
    """Generate the birth-death recovery mesh and invariant distribution.

    Quantile density proportional to (1-y^2)^(alpha/3) + regularization.
    The proof regularizes before taking the large-count limit. The figures
    also show the unregularized quantile mesh as a numerical example.
    """
    c = coeff(h)
    require(m >= 2 and 0 < h < 3 and regularization >= 0, "mesh domain")
    lam, alpha = c["lam"], c["alpha"]
    r = np.linspace(0, 1, m)
    shape = 1 + alpha/3
    if regularization == 0:
        y = 2*betaincinv(shape, shape, r)-1
    else:
        left = np.full(m, -1.0)
        right = -left
        normal = beta_fn(.5, shape)
        for _ in range(60):
            mid = (left+right)/2
            prob = (normal * betainc(shape, shape, (mid+1)/2)
                    + regularization*(mid+1)) / (normal+2*regularization)
            mask = prob < r
            left = np.where(mask, mid, left)
            right = np.where(mask, right, mid)
        y = (left+right)/2
    y = (y-y[::-1])/2
    y[0], y[-1] = -1.0, 1.0
    b = math.sqrt(lam/(lam-2*h+h*(y[1]-y[0])))
    x = b*y
    dx = np.diff(x)
    P = lam - (lam-2*h)*x*x
    plus = np.r_[h*b/dx[0], (P[1:-1]-h*x[1:-1]*dx[:-1]) /
                 (dx[1:]*(dx[1:]+dx[:-1]))]
    minus = plus[::-1].copy()
    require(min(plus) > 0, "nonpositive birth rate")
    lp = np.r_[0.0, np.cumsum(np.log(plus)-np.log(minus))]
    p = np.exp(lp - lp.max())
    p = (p+p[::-1])/(2*p.sum())
    return x, p


def discrete(h, x, p):
    """Independently solve the tridiagonal reduced problem and check (R)."""
    const = coeff(h)
    require(min(p)>0 and np.all(np.diff(x)>0), "invalid support")
    require(max(abs(p.sum()-1), abs(p@x), abs(p@(x*x)-1)) < 2e-9,
            "invalid moments")
    u = x*x-1
    dx = np.diff(x)
    ml = -h*np.cumsum(p*x)[:-1]
    mr = h*np.cumsum((p*x)[::-1])[::-1][1:]
    M = np.where(x[:-1]<0, ml, mr)
    conductance = M/dx
    require(np.min(conductance)>0, "conductance")
    band = np.zeros((2,len(p)))
    band[0] = p + np.r_[0,conductance] + np.r_[conductance,0]
    band[1,:-1] = -conductance
    f = solveh_banded(band,p*u,lower=True)
    v = p@(u*u)
    g = const["beta"]*v - p@(u*f)
    d = M@dx**3
    gap = const["Ginf"]-g
    err = f-const["kappa"]*u
    residual = p@(err*err)+conductance@np.diff(err)**2
    exact_gap = const["kappa"]**2*d/3+residual
    if h <= 3:
        require(abs(gap-exact_gap)<3e-8, "defect identity")
    return dict(G=float(g), D=float(d), residual=float(residual),
                Ggap=float(gap), gap_from_identity=float(exact_gap),
                F4=float(const["C"]-const["Gamma"]*g),
                V=float(v))


def values(xs):
    return [x if isinstance(x, mpf) else mpf(str(x)) for x in xs]


def normalized_atoms(nodes, weights):
    w = values(weights)
    p = [v/sum(w) for v in w]
    v = values(nodes)
    mean = sum(x*m for x,m in zip(v,p))
    std = mp.sqrt(sum((x-mean)**2*m for x,m in zip(v,p)))
    return [(x-mean)/std for x in v], p


def pair_cost(u,v):
    require(u>0 and v>0, "irreversible edge or invalid rate")
    return (u-v)*mp.log(u/v)


def benchmark(a,h):
    return 4*a*mp.atanh(a)+2*a*mp.atanh(2*a/h)


def recovery(h, a, x, p, check_transform=False):
    """Exact-construction formulas evaluated at high precision.

    The two-dimensional closure and the complete dwell transform are
    checked against an independently assembled full killed generator.
    """
    h,a = values([h,a])
    n = len(p)
    require(len(x)==n and n>=2, "node count")
    dot = lambda g: sum(w*v for w,v in zip(p,g))
    require(max(abs(sum(p)-1),abs(dot(x)),abs(dot([v*v for v in x])-1))
            < mpf("1e-55"), "normalization")
    u = [v*v-1 for v in x]
    dx = [x[i+1]-x[i] for i in range(n-1)]
    C = [-h*sum(p[j]*x[j] for j in range(i+1))/dx[i] for i in range(n-1)]
    M = mp.diag(p)
    for i,c in enumerate(C):
        M[i,i] += c
        M[i+1,i+1] += c
        M[i,i+1] = M[i+1,i] = -c
    f = list(mp.lu_solve(M,mp.matrix([m*v for m,v in zip(p,u)])))
    r = [((1+1/h**2)*v-(1+1/h)**2*w)/2 for v,w in zip(u,f)]
    eta = dot([v*w for v,w in zip(x,r)])
    b = mp.sqrt(1+(a*eta)**2)-a*eta
    z = [b*v for v in x]
    t = [1-a*v for v in z]
    al = [m*(1+a*v+2*a*a*g) for m,v,g in zip(p,z,r)]
    de = [m*v for m,v in zip(p,t)]
    S = mp.matrix(n,n)
    F = sum(pair_cost(l,r0) for l,r0 in zip(al,de))
    traffic = mpf(0)
    current = mpf(0)
    minflux = min(al+de)
    for i in range(n-1):
        current += al[i]-de[i]
        dz = z[i+1]-z[i]
        left = (p[i]*(-h*z[i]-a*(1+z[i]**2))+traffic)/dz
        right = left-current
        F += pair_cost(left,right)
        S[i,i+1] = left/p[i]
        S[i+1,i] = right/p[i+1]
        minflux = min(minflux,left,right)
        traffic = right*dz
    for i in range(n):
        S[i,i] = -t[i]-sum(S[i,j] for j in range(n))
    law = max(abs(sum(al)-1),abs(sum(de)-1),abs(dot(z)),
              abs(sum(l*v for l,v in zip(al,z))-a),
              mp.norm(mp.matrix(p).T*S+mp.matrix(al).T,mp.inf),
              mp.norm(S*mp.matrix(z)+(1+h)*mp.matrix(z)+a*mp.ones(n,1),
                      mp.inf))
    if check_transform:
        for w in values([.1,.75,3,11]):
            actual = (mp.matrix(al).T * mp.lu_solve(w*mp.eye(n)-S,
                                                   mp.matrix(t)))[0]
            target = ((1-a*a)*w+1+h+a*a)/((w+1)*(w+1+h)+a*a)
            law = max(law,abs(actual-target))
    require(law < mpf("1e-50") and minflux>0,"closure or positivity")
    g = ((3-h)/(3*(1+h))*dot([v*v for v in u])
         - dot([v*w for v,w in zip(u,f)]))
    predicted = 4* (1+1/h)*a**2 + (mpf(4)/3+16/(3*h**3)
                                     -(1+1/h)**4*g)*a**4
    return dict(F=F,G=g,law_error=law,minflux=minflux,
                error_over_a4=(F-predicted)/a**4)


def critical_example(a,tau=0):
    """Off-center insertion at h = 3 + tau*a. Exact formulas at 85 digits."""
    a,tau = values([a,tau])
    y = -mp.sqrt(mpf(1)/2)
    c = -(tau+8*y/3)/(8*(1-y*y))
    h = 3+tau*a
    eps = c*a
    D = eps*(1-y*y)/(1-eps*(1+y*y))
    discr = mp.sqrt((D*y)**2+4*(1+D))
    s,t = (D*y-discr)/2, (D*y+discr)/2
    pt = (-eps*y-(1-eps)*s)/(t-s)
    x,p = [s,y,t],[1-eps-pt,eps,pt]
    res = recovery(h,a,x,p,True)
    require(abs(sum(m*v**3 for m,v in zip(p,x)))<mpf("1e-55"),
            "skewness of critical example")
    return dict(a=float(a),tau=float(tau),
                scaled_saving=float((benchmark(a,h)-res["F"])/a**6),
                prediction=float(mpf(4)/243*(1-y*y)*(tau+8*y/3)**2),
                law_error=float(res["law_error"]),
                minflux=float(res["minflux"]))



def validate_discrete():
    rng = np.random.default_rng(164297)
    largest = 0.
    checked = 0
    for h in (.35, .5, 1, 1.8, 2, 2.8, 3, 3.4):
        pars = coeff(h)
        for m in (2,3,4,7,13):
            for _ in range(50):
                x = np.cumsum(rng.uniform(.1, 2.0, m))
                w = rng.uniform(.15,1.0,m)
                p = w/w.sum()
                x -= p@x
                x /= np.sqrt(p@(x*x))
                q = discrete(h,x,p)
                require(q["G"]<=pars["Ginf"]+1e-9, "global upper bound")
                if m<=3:
                    require(q["G"]<=pars["G3"]+1e-9, "ternary bound")
                if m==2:
                    require(q["G"]<1e-9, "two-point bound")
                if h<=3:
                    largest = max(largest,abs(q["Ggap"]-q["gap_from_identity"]))
                checked += 1
        if h<3:
            ell=(1+h)/(1-math.sqrt(h/3))-1
            radius=math.sqrt(ell/(ell-h))
            p=np.array([.5,radius**2-1,.5])/radius**2
            q=discrete(h,np.array([-radius,0,radius]),p)
            require(abs(q["G"]-pars["G3"])<1e-12,"ternary equality")
    return {"number_of_finite_supports": checked,
            "largest_absolute_error_in_defect_identity": float(largest)}


def validate_recovery():
    checks = []
    x,p = normalized_atoms([-3,-2,.2,1,3],[.11,.29,.13,.31,.16])
    for h in (1.4,2.,3.2):
        for a in ("0.01","0.001","0.0001","0.000001"):
            row=recovery(h,a,x,p,True)
            checks.append(dict(a=float(a),h=h,**{k:float(v) for k,v in row.items()}))
            require(abs(row["error_over_a4"])<mpf(a),"recovery expansion")
    return checks


def save_table(name, rows):
    with (HERE/name).open("w", newline="", encoding="ascii") as stream:
        writer = csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


BLUE = "#114E6C"
RED = "#B44D30"
GREEN = "#00816E"
INK = "#18242F"
GRAY = "#7A858F"


def axes_pair():
    fig,ax=plt.subplots(1,2,figsize=(7.05,2.47))
    fig.subplots_adjust(left=.084,right=.969,wspace=.32,top=.931,bottom=.204)
    for j,axis in enumerate(ax):
        axis.set_axisbelow(True)
        axis.tick_params(length=3,pad=2.5,width=.7)
        axis.grid(which="major",axis="y",color="#DFE5E8",lw=.55)
        axis.text(-.165,1.022,f"({chr(97+j)})",transform=axis.transAxes,
                  ha="left",va="center",fontsize=9,fontweight="bold")
    return fig,ax


def save_plot(fig,name):
    fig.savefig(HERE/(name+".pdf"),metadata={"CreationDate":None,
                                               "ModDate":None})
    if "--png" in sys.argv:
        fig.savefig(HERE/(name+".png"),dpi=210)
    plt.close(fig)


def plot_hierarchy():
    fig,(ax,bx)=axes_pair()
    rows=[]
    for h in np.linspace(.03,3.3,360):
        row=coeff(h)
        rows.append(dict(h=h,unrestricted=100*row["Gamma"]*row["Ginf"]/row["C"],
                         three_phases=100*row["Gamma"]*row["G3"]/row["C"]))
    ax.plot([v["h"] for v in rows],[v["unrestricted"] for v in rows],
            color=BLUE,lw=1.65,label=r"$m=\infty$")
    ax.plot([v["h"] for v in rows],[v["three_phases"] for v in rows],
            color=RED,lw=1.55,ls=(0,(5,2)),label=r"$m=3$")
    ax.axvline(3,color=GRAY,ls=":",lw=1)
    ax.set(xlim=(0,3.3),ylim=(-.8,25.3),xticks=[0,.5,1,1.5,2,2.5,3],
           xlabel=r"Rate parameter $h$",ylabel=r"Quartic saving (%)")
    ax.legend(loc="upper right")
    checks=[]
    for tau,color,mark in zip([0,.6,1.2],[BLUE,RED,GREEN],["o","s","^"]):
        points=[critical_example(v,tau) for v in np.linspace(.001,.15,26)]
        checks.extend(points)
        bx.plot([v["a"] for v in points],[100*v["scaled_saving"] for v in points],
                color=color,marker=mark,markevery=(2,5),ms=3.4,lw=1.15,
                label=rf"$\tau={tau}$")
        bx.plot(0,100*points[0]["prediction"],mec=color,marker=mark,ms=4.2,
                mfc="white",clip_on=False,zorder=7)
    bx.set(xlim=(0,.15),ylim=(-.08,3.2),xticks=[0,.03,.06,.09,.12,.15],
           xlabel=r"Drive $a$",ylabel=r"$100\,(F_2-T)/a^6$")
    bx.legend(loc="upper right",ncol=1,borderaxespad=0.2)
    save_plot(fig,"hierarchy")
    save_table("quartic_saving.csv",rows)
    save_table("critical_examples.csv",checks)
    return max(v["law_error"] for v in checks)


def plot_meshes():
    fig,(ax,bx)=axes_pair()
    h=2.
    c=coeff(h)
    xr=c["B"]*np.cos(np.linspace(np.pi,0,3001))
    for m,color,style in [(9,RED,"-"),(33,GREEN,"--")]:
        x,p=jacobi_mesh(h,m)
        ax.step(np.r_[-c["B"],x,c["B"]],np.r_[0,np.cumsum(p),1],
                where="post",color=color,lw=1.1,ls=style,label=rf"$m={m}$")
    ax.plot(xr,betainc(c["alpha"],c["alpha"],(1+xr/c["B"])/2),
            color=BLUE,lw=1.42,label=r"$p_*$")
    ax.set(xlim=(-1.23,1.23),ylim=(-.025,1.025),xticks=[-1,-.5,0,.5,1],
           xlabel=r"Projected coordinate $z$",ylabel="Cumulative probability")
    ax.legend(loc="upper left",ncol=3,columnspacing=.85,handlelength=1.5)
    rows=[]
    for h,color,mark in zip([.5,1,2],[BLUE,RED,GREEN],["o","s","^"]):
        const=coeff(h)
        for eps in (0.,1e-3):
            vec=[]
            for n in 2**np.arange(1,12):
                x,p=jacobi_mesh(h,int(n)+1,eps)
                q=discrete(h,x,p)
                vec.append(dict(h=h,regularization=eps,m=int(n)+1,
                                scaled_gap=n*n*q["gap_from_identity"]/const["K"],**q))
            rows.extend(vec)
            if not eps:
                bx.plot([r["m"]-1 for r in vec],[r["scaled_gap"] for r in vec],
                        color=color,marker=mark,ms=3.3,lw=1.05,label=rf"$h={h}$")
                require(abs(vec[-1]["scaled_gap"]-1)<.006,"mesh asymptotic")
    bx.axhline(1,color=GRAY,lw=.9,ls=":",zorder=0)
    bx.set_xscale("log",base=2)
    bx.set(xlim=(1.7,2300),ylim=(.4,1.065),
           xlabel=r"Number of gaps $m-1$",
           ylabel=r"$(m-1)^2[G_\infty-G(p_m)]/K_h$")
    bx.set_xticks([2,8,32,128,512,2048],["2","8","32","128","512","2048"])
    bx.legend(loc="lower right")
    save_plot(fig,"jacobi")
    save_table("meshes.csv",rows)
    return [r for r in rows if r["regularization"]==0 and r["m"]==2049]


def main():
    mpl.rcParams.update({"font.family":"DejaVu Sans","mathtext.fontset":"stix",
        "font.size":8.4,"axes.labelsize":8.7,"axes.spines.top":False,
        "axes.spines.right":False,"axes.linewidth":.7,"legend.fontsize":7.7,
        "legend.frameon":True,"legend.facecolor":"white","legend.edgecolor":"none","legend.framealpha":.95,"legend.handlelength":2,"legend.handletextpad":.55,
        "legend.labelspacing":.32,"text.color":INK,"axes.labelcolor":INK,
        "axes.edgecolor":INK,"xtick.color":INK,"ytick.color":INK,
        "xtick.labelsize":7.6,"ytick.labelsize":7.6,"pdf.fonttype":42})
    const=coeff(2)
    threshold=critical_example("0.00000001")
    require(abs(threshold["scaled_saving"]-64/2187)<1e-8,"critical insertion")
    out={"versions":dict(python=sys.version.split()[0],numpy=np.__version__,
                    scipy=scipy.__version__,mpmath=mp.__version__,matplotlib=mpl.__version__),
         "coefficients":[coeff(h) for h in [.5,1,2,2.9,3,4]],
         "triangle_saving_coefficient_in_original_time":const["Gamma"]*const["Ginf"]/24,
         "triangle_count_gap_per_visit":const["Gamma"]*const["K"],
         "critical_h3_check":threshold,
         "discrete_checks":validate_discrete(),
         "asymmetric_recovery_checks":validate_recovery(),
         "largest_critical_example_closure_error":plot_hierarchy(),
         "large_mesh_examples":plot_meshes()}
    (HERE/"results.json").write_text(json.dumps(out,indent=2)+"\n",encoding="ascii")
    print("Checks passed. Figures, CSV tables and results.json generated.")
    print("Triangle",const)
    print("Critical example",threshold)
    print(out["discrete_checks"])


if __name__=="__main__":
    main()
