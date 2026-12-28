"""Rebuild tables and test the claims via generators, jump traces and exact arithmetic."""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import json
from math import log, sqrt
from pathlib import Path
import numpy as np
from scipy.linalg import expm, eigvalsh_tridiagonal
from scipy.special import ndtr, gammainc
from scipy.sparse import csr_matrix, bmat, diags
from scipy.sparse.linalg import expm_multiply
import certify
import flat
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
SEED = 184309
A, B = 0.6, 0.15


def params(a, b):
    q, c = b/a, (a+b)/2
    z = c+(1+b)/(1-q)
    v = (a-b)/(2+a+b)
    h = (1+c)/z
    G = ((a+b)-2*v*v)/(2+a+b)
    L = h*(a*(1-v)**2+b*(1+v)**2)/4
    U = h*(1+v*v)/2
    def pair(u):
        return ((a+b)*(1+u*u)-(a-b)*u)/2
    travel = (L+c*U)/(1+c)
    root_tail = h*b*(1+v)**2/4
    steady = (pair(h*v)+root_tail+(q*L+b*U)/(1-q))/z
    split = ((a+b)*(1-h)*(1-h*v*v)/2
             +root_tail+(z-1-c)*(a-c)*(U-L)/((1+a)*(1+c)))/z
    assert abs(travel-h*G) < 2e-15 and abs(steady-travel-split) < 2e-14
    assert steady > travel and 0 < h < 1
    return dict(a=a, b=b, z=z, q=q, c=c, v=v, h=h, current=h*v, travel=travel, steady=steady,
                jump=steady/travel-1, passage_mean=1/v, passage_variance=G/v**3)


def rows(stem, values):
    def clean(x):
        if isinstance(x, (float, np.floating)):
            return format(x, ".13g")
        return x
    certify.writer(stem, [{k: clean(v) for k, v in row.items()} for row in values])


def rates(m, a, b, h):
    """States 0,1,...,2m,B. Heat quanta measured in units of the energy gap."""
    n = 2*m+2
    jump = []
    for sign, rate in ((1, a), (-1, b)):
        jump.extend([(0, n-1, rate, sign/2), (n-1, 0, 1., -sign/2)])
    for i in range(1, n-1):
        jump.extend([(i-1, i, h*(b if i % 2 else 1), -0.5),
                     (i, i-1, h*(1 if i % 2 else a), 0.5)])
    return jump


def law(m, a, b):
    # Normalization in log space for reverse weights on long chains.
    v = np.arange(2*m+1)
    ell = (v//2)*log(b/a)+(v % 2)*log(b)
    ell = np.r_[ell, log((a+b)/2)]
    z = np.exp(ell-ell.max())
    return z/z.sum()


def operators(n, j):
    ii, jj, rr, zz = map(np.array, zip(*j))
    def op(w):
        return csr_matrix((w, (jj, ii)), shape=(n, n))
    Q = op(rr)-diags(np.bincount(ii, weights=rr, minlength=n))
    return Q, op(rr*zz), op(rr*zz**2)


def evolve(M, p, t):
    steps = 1+int(t/90)
    for _ in range(steps):
        p = expm_multiply(M*(t/steps), p)
    return p


def uniformize(back, away, times):
    """Poisson clock of rate 2. At step k, absorption occurs with mass loss[k-1]."""
    diag = 1-(back+away)/2
    left, right = back[1:]/2, away[:-1]/2
    p = np.zeros(len(back))
    p[-1] = 1
    last = 2*max(times)
    stop = int(last+14*sqrt(last)+70)
    lost = np.zeros(stop)
    for i in range(stop):
        lost[i] = p[0]*back[0]/2
        u = p*diag
        u[:-1] += p[1:]*left
        u[1:] += p[:-1]*right
        p = u
    assert abs(sum(p)+lost.sum()-1) < 2e-11
    assert gammainc(stop+1, last) < 1e-26
    orders = np.arange(1, stop+1)
    return np.array([gammainc(orders, 2*t)@lost for t in times])


def readout(m, a, b, h, times):
    n = 2*m+2
    pp, pm = law(m, a, b), law(m, b, a)
    jump = rates(m, a, b, h)
    Q, First, Second = operators(n, jump)
    assert np.max(abs(Q@pp)) < 2e-13
    assert np.max(abs(operators(n, rates(m, b, a, h))[0]@pm)) < 2e-13
    assert abs(pp[0]*(a-b)/2-(First@pp).sum()) < 1e-14
    full = bmat([[Q, None, None], [First, Q, None], [Second, 2*First, Q]], format="csr")
    p = expm_multiply(full, np.r_[pm, np.zeros(2*n)], start=0, stop=times[-1], num=len(times))
    pr, d1, d2 = np.split(p, 3, axis=1)
    core = pr[:, 0]*(a-b)/2
    ext = (First@pr.T).sum(axis=0)
    heat = d1.sum(axis=1)
    tail_area = (pm[:-1]-pr[:, :-1]) @ (np.arange(n-1)/2)
    var = d2.sum(axis=1)-heat**2
    noise = 2*(First@d1.T).sum(axis=0)+(Second@pr.T).sum(axis=0)-2*heat*ext
    assert np.max(abs(pr.sum(axis=1)-1)) < 5e-12 and var.min() > -2e-9
    # First entrance into A including an exponential time if starting at B.
    surv = expm_multiply(Q[1:, 1:], pm[1:], start=0, stop=times[-1], num=len(times)).sum(axis=1)
    return [dict(m=m, h=h, t=t, scaled=t*h*params(a, b)["v"]/m, stationary=(a-b)*pp[0]/2,
                 gateway=core[i], total=ext[i], side=ext[i]-core[i], heat=heat[i],
                 side_heat=tail_area[i], heat_discrepancy=heat[i]-t*(a-b)*pp[0]/2,
                 variance=var[i], noise=noise[i], hit=1-surv[i])
            for i, t in enumerate(times)]


def passage(m, a, b):
    """Endpoint passage. Independent spectral moments and survival evaluation."""
    p = params(a, b)
    mu, var = p["passage_mean"], p["passage_variance"]
    back = np.tile([1., a], m)
    away = np.r_[np.tile([1., b], m)[:-1], 0.]
    diag = back+away
    eigen = eigvalsh_tridiagonal(diag, -np.sqrt(back[1:]*away[:-1]))
    assert eigen.min() > 0
    K = diags([back[1:], -diag, away[:-1]], offsets=[-1, 0, 1], format="csr")
    rate = np.zeros(2*m)
    rate[-1] = 1
    expected = mu*m-2*b*(1+a)/(a-b)**2*(1-(b/a)**m)
    time, variance = (1/eigen).sum(), (1/eigen**2).sum()
    assert abs(time-expected) < 1e-8
    s = sqrt(var*m)
    left, right = mu*m-3.5*s, mu*m+3.5*s
    assert left > 0
    x = np.linspace(-3.5, 3.5, 141)
    cdf = uniformize(back, away, mu*m+x*s)
    p_left = evolve(K.T, rate, left)
    ref = 1-expm_multiply(K.T, p_left, start=0, stop=right-left, num=len(x)).sum(axis=1)
    difference = float(max(abs(cdf-ref)))
    assert difference < 3e-10
    assert cdf.min() >= -2e-10 and np.min(np.diff(cdf)) > -2e-10
    line = [dict(m=m, x=xi, t=mu*m+xi*s, cdf=pi, exponential=ri, gaussian=ndtr(xi))
            for xi, pi, ri in zip(x, cdf, ref)]
    return dict(m=m, mean=time, variance=variance, mean_shift=time-m*mu,
                variance_shift=variance-m*var, grid_error=max(abs(cdf-ndtr(x))),
                cross_check=difference, spectral_min=eigen.min()), line


def trajectories(m, a, b, h, windows, size, rng, configuration=None):
    """Independent continuous-time simulations, counting signed jumps at both baths."""
    n = 2*m+2
    by = [[] for _ in range(n)]
    jump, start, seed = configuration or (rates(m, a, b, h), law(m, b, a), SEED)
    for i, k, r, z in jump:
        by[i].append((k, r, z))
    total = np.array([sum(r for _, r, _ in group) for group in by])
    top = max(map(len, by))
    target = np.zeros((n, top), dtype=int)
    prob = np.ones((n, top))
    inc = np.zeros((n, top))
    for i, group in enumerate(by):
        cur = 0.
        for j, (k, r, val) in enumerate(group):
            cur += r/total[i]
            target[i, j], prob[i, j], inc[i, j] = k, cur, val
        prob[i, len(group)-1] = 1
    x = rng.choice(n, size, p=start)
    t = rng.exponential(1/total[x])
    records = []
    Q, D, D2 = operators(n, jump)
    full = bmat([[Q, None, None], [D, Q, None], [D2, 2*D, Q]], format="csr")
    for left, right in windows:
        for edge in (left, right):
            values = np.zeros(size)
            idx = np.flatnonzero(t <= edge)
            while idx.size:
                old = x[idx]
                coin = rng.random(len(idx))
                j = (coin[:, None] >= prob[old]).sum(axis=1)
                values[idx] += inc[old, j]
                x[idx] = target[old, j]
                t[idx] += rng.exponential(1/total[x[idx]])
                idx = idx[t[idx] <= edge]
        dt = right-left
        initial = evolve(Q, start, left)
        out = evolve(full, np.r_[initial, np.zeros(2*n)], dt)
        _, first, second = out.reshape(3, n).sum(axis=1)
        avg, var = first/dt, (second-first**2)/dt
        mc1, mc2 = values.mean()/dt, values.var(ddof=1)/dt
        se1 = sqrt(mc2/dt/size)
        se2 = ((values-values.mean())**2).std(ddof=1)/sqrt(size)/dt
        assert abs(mc1-avg) < 6*se1 and abs(mc2-var) < 6*se2
        records.append(dict(m=m, a=a, b=b, h=h, start=left, stop=right, runs=size, seed=seed,
                            exact_mean=avg, mc_mean=mc1, se_mean=se1, exact_variance=var,
                            mc_variance=mc2, se_variance=se2))
    return records


def check_equalities(m, a, b):
    p = params(a, b)
    h = p["h"]
    n = 2*m+2
    Q, D, D2 = operators(n, rates(m, a, b, h))
    # Finite, exact Poisson corrector, independent of the limiting expression.
    pp = law(m, a, b)
    pm = law(m, b, a)
    one = np.ones(n)
    drift = D.T@one
    I = pp@drift
    C = Q.toarray().T.copy()
    rhs = drift-I
    C[0] = pp
    rhs[0] = 0
    chi = np.linalg.solve(C, rhs)
    err = np.max(abs(Q.T@chi-(drift-I)))
    V = sum(pp[i]*r*(z-chi[k]+chi[i])**2 for i, k, r, z in rates(m, a, b, h))
    # A second solution in the forward convention.
    T = Q.toarray().copy()
    T[0] = one
    rhs_p = I*pp-D@pp
    rhs_p[0] = 0
    aux = np.linalg.solve(T, rhs_p)
    alt = sum(D2@pp)+2*sum(D@aux)
    assert err < 6e-13 and abs(V-alt) < 1e-11
    lnR = log(pp[0]/pm[0])
    J = (pp-pm)@(np.log(pp)-np.log(pm))
    side = (pm[:-1]-pp[:-1])@(np.arange(n-1)*0.5)
    assert abs(2*log(a/b)*side-J) < 1e-11
    assert abs(I-p["current"]-h*b*(1+p["v"])/2*pp[-2]) < 2e-15
    return dict(m=m, log_ratio=lnR, current=I, side_heat=side, entropy_sum=J,
                noise=V, lag_noise=p["travel"], limit_noise=p["steady"], drift_residual=err,
                secondary_residual=abs(alt-V), max_response_error=(p["v"]/2+
                    h*b*(1+p["v"])/2*(0.5+2/(h*(a-b)))))


def branch_limit():
    """Two upward options at each low state, one exit to the next low state at each peak."""
    a, b = 0.75, 0.01
    systems = []
    for d in (1, 2, 3, 4, 5):
        delta = log(a/b)+log(d)
        cost = (2+a+d*b)/(a-d*b)/delta
        current = (a-b)/2 / ((a+b)/2 + (1+d*b)/(1-d*b/a))
        for m in (8, 32, 128):
            q = d*b/a
            off = d*a/b
            zp = (a+b)/2+(1+d*b)*(1-q**m)/(1-q)+q**m
            scaled = (a+b)/2*off**(-m)+(1+d*a)*(1-off**(-m))/(off-1)+1
            log_rate = m*log(off)+log(scaled/zp)
            v = (a-d*b)/(2+a+d*b)
            mean = m/v-2*d*b*(1+a)/(a-d*b)**2*(1-q**m)
            systems.append(dict(d=d, m=m, logR=log_rate, time_per_log=mean/log_rate,
                                states=2+2*sum(d**k for k in range(1, m+1)), on_limit=current,
                                asymptotic=cost))
    assert systems[3]["asymptotic"] < systems[0]["asymptotic"]
    rows("branching", systems)


def stationary_front():
    params_list = [(F(3, 5), F(3, 20)), (F(4, 5), F(3, 5)), (F(1, 3), F(1, 17))]
    data = []
    for a, b in params_list:
        for n in range(2, 83):
            R, d, s, p, r = certify.broom(n, a, b)
            path_p, path_r = certify.ladder(n//2, a, b)
            if n % 2:
                path_p += b*(b/a)**(n//2)
                path_r += a*(a/b)**(n//2)
            assert R >= path_r/path_p
            data.append(dict(n=n, a=float(a), b=float(b), depth=d, leaves=s, ratio=float(R),
                             current=float((a-b)/(2*p)), path_ratio=float(path_r/path_p),
                             ratio_gain=float(R*path_p/path_r)))
    rows("front", data)


def entropy_crosscheck(rng):
    errors = []
    for _ in range(320):
        n = int(rng.integers(2, 14))
        a, b = sorted(rng.uniform(0.16, 0.9, 2), reverse=True)
        l = rng.uniform(.02, .98)
        r, C = 1-l, log(a/b)
        parent = [0]+[int(rng.integers(i)) for i in range(1, n)]
        d, psi = [0], [0.]
        wp, wm = [1.], [1.]
        for pa in parent[1:]:
            d.append(d[pa]+1)
            up = 1 if d[-1] % 2 else -1
            left = rng.integers(2)
            wp.append(wp[pa]*(a if left else b)**up)
            wm.append(wm[pa]*(b if left else a)**up)
            psi.append(psi[pa]+up*(1 if left else -1)*C)
        wp, wm = np.r_[wp, l*a+r*b], np.r_[wm, l*b+r*a]
        pp, pm = wp/wp.sum(), wm/wm.sum()
        measured = (pp[:-1]-pm[:-1])@psi
        correction = (pp[-1]-pm[-1])*log(wp[-1]/wm[-1])
        direct = (pp-pm)@(np.log(pp)-np.log(pm))-correction
        by_entropy = (2*(log(wp.sum()*wm.sum())+pp@np.log(pp)+pm@np.log(pm))
                      -(pp+pm)@np.log(wp*wm)-correction)
        errors.append(max(abs(measured-direct), abs(by_entropy-measured)))
    assert max(errors) < 1e-12
    return dict(unequal_cases=len(errors), entropy_residual=max(errors))


def random_trees(rng):
    """Check arbitrary kinetic disorder and the deadline bound with dense matrix exponentials."""
    cases, worst, ident = 0, -1., 0.
    for _ in range(280):
        a, b = sorted(rng.uniform(0.06, 0.94, 2), reverse=True)
        n = int(rng.integers(4, 28))
        parent = np.array([0]+[i-1 if rng.random() < .7 else rng.integers(i) for i in range(1, n-1)])
        depth, sign = [0], [0]
        for i in range(1, n-1):
            depth.append(depth[parent[i]]+1)
            sign.append(1 if rng.random() < .5 else -1)
        h = rng.uniform(.02, 1, n-1)
        pi = []
        for l, r in ((a, b), (b, a)):
            jump = [(0, n-1, l, 0.), (0, n-1, r, 0.), (n-1, 0, 2., 0.)]
            for i in range(1, n-1):
                p = parent[i]
                u, d = (p, i) if depth[i] % 2 else (i, p)
                jump.extend([(u, d, h[i]*(l if sign[i] == 1 else r), sign[i]*.5),
                             (d, u, h[i], -sign[i]*.5)])
            Q, J, _ = operators(n, jump)
            mat = Q.toarray()
            mat[0] = 1.
            pi.append(np.linalg.solve(mat, np.eye(n)[0]))
            if l == a:
                Q0, marker, system = Q, J, mat
        pp, pm = pi
        assert min(pp) > 0 and min(pm) > 0
        rhs = pp-pm
        rhs[0] = 0
        area = sum(marker@np.linalg.solve(system, rhs))
        Jeff = ((pp-pm)@(np.log(pp)-np.log(pm)))/(2*log(a/b))
        ident = max(ident, abs(Jeff-area))
        t = rng.uniform(0.1, 12)
        arrival = 1-expm((Q0[1:, 1:]*t).toarray()).sum(axis=0)
        for k in range(1, max(depth)//2+1):
            base = operators(2*k+2, rates(k, a, b, 1.))[0][1:-1, 1:-1]
            fast = 1-expm((base*t).toarray())[:, -1].sum()
            deep = np.where(np.array(depth[1:]) >= 2*k)[0]
            worst = max(worst, float((arrival[deep]-fast).max()))
            assert (arrival[deep] <= fast+1e-10).all()
            cases += len(deep)
    assert ident < 3e-7
    return dict(random_trees=280, comparisons=cases, greatest_signed_gap=worst, side_identity_error=ident)


def main():
    certify.run()
    flat.main(operators, rows, trajectories)
    p = params(A, B)
    print("matched ladder", p, flush=True)
    stationary_front()
    branch_limit()
    grid = [check_equalities(m, A, B) for m in (1, 2, 3, 4, 5, 7, 10, 14, 20, 32, 64, 128, 256)]
    rows("limit", grid)
    assert abs(grid[-1]["noise"]-p["steady"]) < 3e-12
    assert min(x["noise"] for x in grid) > p["travel"]
    for a in np.linspace(.06, .98, 30):
        for factor in np.linspace(.005, .99, 50):
            params(a, a*factor)
    stats = random_trees(np.random.default_rng(SEED+1))
    stats.update(entropy_crosscheck(np.random.default_rng(SEED+2)))
    print(stats, flush=True)
    summary, lines = [], []
    for m in (32, 64, 128, 256, 512, 1024):
        row, line = passage(m, A, B)
        summary.append(row)
        lines.extend(line)
    rows("passage", summary)
    rows("profile", lines)
    print("endpoint", summary[-1], flush=True)
    m = 96
    traces = []
    for h in (1., p["h"], .42):
        data = readout(m, A, B, h, np.linspace(0., 2200., 1101))
        if h == p["h"]:
            stats["max_grid_discrepancy"] = max(abs(s["heat_discrepancy"]) for s in data)
            assert stats["max_grid_discrepancy"] < grid[-1]["max_response_error"]
        traces.extend(data)
    rows("switch", traces)
    windows = [(160., 320.), (1280., 1440.)]
    runs = trajectories(m, A, B, p["h"], windows, 12000, np.random.default_rng(SEED))
    rows("jump_trials", runs)
    print("trials", runs, flush=True)
    record = dict(seed=SEED, params=p, checks=stats, noise_grid=1500, tree_seed=SEED+1,
                  corr_bound=grid[-1]["max_response_error"], windows=windows, ensemble=12000)
    (HERE/"checks.json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
