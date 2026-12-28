"""CPU checks for Sharp limits on the gain from timing a rare current reversal.

Python 3.10+ with numpy, scipy and mpmath. Add matplotlib for --plot.
Run python verify.py --plot. Output files are placed beside this script.
No network connection or experimental data are required.
"""
import os
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS",
            "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
import json
from math import exp, expm1, log, log1p, sqrt
from pathlib import Path
import mpmath as mp
import numpy as np
import scipy
from scipy.linalg import eig
from scipy.optimize import brentq, minimize, minimize_scalar

HERE = Path(__file__).resolve().parent
SEED = 902710


def D(x, y):
    """Poisson relative entropy with continuous extension at x=0."""
    if x <= 0:
        assert x > -1.e-13
        return y
    t = (x-y)/y
    if abs(t) < 1.e-3:
        return y*t*t*(.5+t*(-1/6+t*(1/12+t*(-1/20+t/30))))
    return x*log(x/y)-x+y


def gain_cost(a, L, s, alpha=None):
    A = 1/expm1(a)
    C = 1 + A
    if alpha is None:
        alpha = 1-2*s/(C+A)
    return D(C-s, alpha*C) + D(A-s, alpha*A) + L*D(C-s, A)


def envelope(a, L):
    """Return gain per unit current, test field, slow root plus one, and s."""
    if L == 0:
        return 0., a, exp(a), 0.
    A = 1/expm1(a)
    V = 2*A+1
    lo, hi = 0., min(A, 1.)
    # At large L the closest float to the minimizer can be the boundary A.
    # Work from below to avoid taking log(0). The cost remains continuous.
    for _ in range(75):
        s = (lo+hi)/2
        if s == lo or s == hi:
            break
        alpha = 1-2*s/V
        test = ((L+1)*log1p((1-s)/A) + log((A-s)/A)
                - 2*log(alpha)-a)
        if test > 0:
            lo = s
        else:
            hi = s
    s = lo
    alpha = 1-2*s/V
    b = (L+1)*log1p((1-s)/A)-log(alpha)
    return gain_cost(a, L, s), b, 1+(1-s)/A, s


def split_gain(d, e, L):
    """Independently minimize first over alpha, then over s."""
    if L == 0:
        return 0.
    A, Av = 1/expm1(d), 1/expm1(e)
    V, Vv = 2*A+1, 2*Av+1

    def objective(s):
        def der(alpha):
            return V-(V-2*s)/alpha-(sqrt(alpha**-2+4*Av*(1+Av))-Vv)
        alpha = brentq(der, .01, 1.) if der(1.) > 0 else 1.
        t = .5*(sqrt(1+4*alpha**2*Av*(1+Av))-1)
        # Subtraction of e interchanges the reference directions.
        K = D(1+t, alpha*(1+Av))+D(t, alpha*Av)
        return K+gain_cost(d, L, s, alpha)

    upper = min(1., A)
    val = minimize_scalar(objective, method="bounded", bounds=(0., upper),
                          options={"xatol": 1.e-12})
    return min(val.fun, objective(0.), objective(upper))


def scalar_checks():
    gap = root = dual = 0.
    tested = 0
    for a in (.035, .19, .45, log(2), .827, 1., 1.6, 3., 5.):
        for L in (1, 2, 3, 6, 12, 40, 120, 480):
            v, b, x, _ = envelope(a, L)
            lim = min(1., 1/expm1(a))
            res = minimize_scalar(lambda s: gain_cost(a, L, s),
                                  bounds=(0., lim), method="bounded",
                                  options={"xatol": 1.e-14})
            direct = min(res.fun, gain_cost(a, L, lim))
            gap = max(gap, abs(direct-v))
            root = max(root, abs(exp(b-L*log(x))+exp(a-b)-1-exp(a)))
            dual = max(dual, abs(b-L*(x-1)/expm1(a)-a-v))
            assert -1.e-10 <= v <= L*a+1.e-10
            tested += 1
    assert gap < 1.e-7 and root < 1.e-8 and dual < 1.e-8
    for a in (.18, log(2), .93, 1.8, 4.):
        for L in (1, 3, 6):
            values = [split_gain(d, a-d, L) for d in np.linspace(.05*a, .99*a, 13)]
            assert np.all(np.diff(values) > 0)
            assert values[-1] < envelope(a, L)[0]
    assert abs(log(2)+gain_cost(log(2), 0, 1.)-log(3)) < 1.e-14
    small = gain_cost(.0001, 0, 1.) / (.0001**3/4)
    assert abs(small-1) < .001
    sizes = (10, 100, 1000, 10000, 1000000)
    near = []
    for a in (.55, log(2), .8):
        values = [envelope(a, L)[0] for L in sizes]
        if a <= log(2):
            pred = gain_cost(a, 0, 1.)
            assert abs(values[-1]-pred) < .0003
        else:
            pred = D(1, 1/expm1(a))
            assert abs(values[-1]/sizes[-1]-pred) < .00001
        near.append(dict(a=a, gain=values, limit_or_slope=pred))
    return dict(tests=tested, max_minimization_gap=gap, max_root_residual=root,
                max_dual_residual=dual, small_a_coefficient_ratio=small,
                L_values=sizes, large_L=near)


def generator(W):
    return W - np.diag(W.sum(axis=1))


def stationary(Q):
    m = Q.T.copy()
    m[-1] = 1
    pi = np.linalg.solve(m, np.eye(len(Q))[-1])
    assert min(pi) > 0 and np.max(abs(pi @ Q)) < 1e-11
    return pi


def pressure(Q, edges, b):
    """Independent full-generator Perron eigenvalue and gradient."""
    T = Q.copy()
    for (u,v), z in zip(edges, b):
        T[u,v] *= exp(-z)
        T[v,u] *= exp(z)
    val, left, right = eig(T, left=True, right=True)
    k = np.argmax(val.real)
    assert abs(val[k].imag) < 1.e-9
    l, h = left[:,k].real, right[:,k].real
    g = [(l[v]*T[v,u]*h[u]-l[u]*T[u,v]*h[v])/(l @ h) for u,v in edges]
    return val[k].real, np.asarray(g)


def route_count(H, u, v, avoid=()):
    """Exhaustive simple-path search, used only on small test graphs."""
    if u == v:
        return 0
    sets = []
    banned = set(avoid)-{u,v}

    def visit(i, used):
        if i == v:
            sets.append(used)
            return
        for k in np.nonzero(H[i] > 0)[0]:
            if k not in used and k not in banned:
                visit(k, used | {k})

    visit(u, {u})
    assert sets
    return max(len(s-t) for s in sets for t in sets)


def durations(Q, u, v, theta):
    I = sorted(set(range(len(Q)))-{u,v})
    G = np.linalg.inv(theta*np.eye(len(I))-Q[np.ix_(I,I)])

    def law(x, y):
        b = G @ Q[I,y]
        l = Q[x,I]
        U = l @ b
        m = l @ G @ b / U
        variance = 2*l @ G @ G @ b / U - m*m
        return np.array([U, m, variance])
    return np.array([law(u,v), law(v,u)])


def single(Q):
    pi = stationary(Q)
    u,v = 0,1
    if pi[0]*Q[0,1] < pi[1]*Q[1,0]:
        u,v = v,u
    j = pi[u]*Q[u,v]-pi[v]*Q[v,u]
    assert j > 1.e-7
    edge = [(u,v)]
    hidden = Q.copy()
    hidden[u,v] = hidden[v,u] = 0.
    L = route_count(hidden, u, v)
    zero = durations(Q, u, v, 0.)
    a = log(Q[u,v]*zero[1,0]/(Q[v,u]*zero[0,0]))
    e = log(pi[u]*Q[u,v]/(pi[v]*Q[v,u]))
    d = a-e
    assert d > 0 and e > 0
    val, grad = pressure(Q, edge, [a])
    derivative_error = abs(grad[0]-j/(1+j*(zero[0,1]-zero[1,1])))
    assert abs(val) < 1.e-10 and derivative_error < 1.e-10
    high = max(1., a)
    while pressure(Q, edge, [high])[1][0] < j:
        high *= 1.5
    opt = brentq(lambda b: pressure(Q, edge, [b])[1][0]-j, 0., high)
    theta = pressure(Q, edge, [opt])[0]
    gain = opt-theta/j-a
    bound = envelope(a, L)[0]
    extra = split_gain(d, e, L)
    assert -1.e-8 <= gain <= extra+1.e-8 <= bound+3.e-8
    if theta < -1.e-8:
        assert gain <= faster(d,e,L)[0]+1.e-8 and gain<a+1.e-8
    assert L <= len(Q)-3
    decay = -max(np.linalg.eigvals(Q[2:,2:]).real)
    route_error = clock_error = 0.
    A = 1/expm1(d)
    C = A+1
    for z in (-.8*decay, -.25*decay, 0., .3*decay, 2*decay, theta):
        law = durations(Q, u, v, z)
        for l, k in ((0,1), (1,0)):
            route_error = max(route_error, max(law[l,1]-law[k,1],0)**2-L*law[l,2])
        f = -np.log(law[:,0]/zero[:,0])
        for s in (0., .5*min(A,1.), min(A,1.)):
            shift = -s if z >= 0 else s
            W = (C+shift)*f[0]+(A+shift)*f[1]-z*(A*zero[0,1]+C*zero[1,1])
            clock_error = max(clock_error, W-L*(D(C-s,A) if z>=0 else D(A+s,C)))
    assert route_error < 1.e-9 and clock_error < 1.e-8
    return dict(n=len(Q), L=L, j=j, a=a, d=d, b=opt, theta=theta, gain=gain,
                split=extra, bound=bound, root_error=abs(val),
                derivative_error=derivative_error, route_excess=route_error,
                clock_excess=clock_error)


def single_tests(rng):
    rows = []
    for n in range(3, 9):
        for rep in range(24):
            W = np.zeros((n,n))
            path = [0, *range(2,n), 1, 0]
            support = {tuple(sorted((u,v))) for u,v in zip(path,path[1:])}
            for u in range(n):
                for v in range(u+1,n):
                    if (u,v) in support or rng.random() < (.12, .32, .76)[rep%3]:
                        W[u,v], W[v,u] = np.exp(rng.uniform(-1.55,1.55,2))
            rows.append(single(generator(W)))
    pos = [row for row in rows if row["theta"] > 1.e-8]
    neg = [row for row in rows if row["theta"] < -1.e-8]
    assert pos and neg
    return dict(tests=len(rows), positive=len(pos), negative=len(neg),
                examples=[max(seq, key=lambda r: r["gain"]) for seq in (pos, neg)],
                maxima={key: max(row[key] for row in rows)
                        for key in ("root_error", "derivative_error",
                                    "route_excess", "clock_excess")})

def multi(Q, edges):
    """Test vector Legendre transform and both of its upper estimates."""
    n = len(Q)
    pi = stationary(Q)
    T = Q.copy()
    per = [e for u,v in edges for e in ((u,v),(v,u))]
    flows = np.array([pi[u]*Q[u,v] for u,v in per])
    j = flows[::2]-flows[1::2]
    r = flows.sum()
    nu = flows/r
    for u,v in edges:
        T[u,v] = T[v,u] = 0.
    G = np.linalg.inv(-T)
    m = len(per)
    rev = np.arange(m)^1
    K = np.array([[G[y,z]*Q[z,w] for z,w in per] for x,y in per])
    P = nu[:,None]*K
    R = P.T[np.ix_(rev, rev)]
    assert np.max(abs(K.sum(axis=1)-1)) < 1.e-11
    assert np.max(abs(nu @ K - nu)) < 1.e-11
    mask = P > 0
    assert np.array_equal(mask, R > 0)
    visible = r*(nu @ np.log(nu/nu[rev]))
    seq = r*np.sum(R[mask]*np.log(R[mask]/P[mask])) - visible
    order = seq
    for i,(x,y) in enumerate(per):
        for k,(z,w) in enumerate(per):
            if P[i,k] > R[i,k]:
                order += r*route_count(T,y,z)*D(P[i,k],R[i,k])
    grouped = np.zeros((n,n))
    for i,(x,y) in enumerate(per):
        for k,(z,w) in enumerate(per):
            grouped[y,z] += P[i,k]
    refined = seq
    for y,z in zip(*np.nonzero(grouped>grouped.T)):
        refined += r*route_count(T,y,z)*D(grouped[y,z], grouped[z,y])
    E = sorted({u for u,v in per})
    I = sorted(set(range(n))-set(E))
    U = T[np.ix_(E,E)].copy()
    if I:
        U += T[np.ix_(E,I)] @ np.linalg.inv(-T[np.ix_(I,I)]) @ T[np.ix_(I,E)]
    trace = visible
    extra = 0.
    for i,u in enumerate(E):
        for k,v in enumerate(E[:i]):
            if U[i,k] > 0:
                A,C = sorted((pi[u]*U[i,k], pi[v]*U[k,i]))
                trace += (C-A)*log(C/A)
                extra += route_count(T,u,v,E)*D(C,A)
    sigma = sum(pi[u]*Q[u,v]*log(pi[u]*Q[u,v]/(pi[v]*Q[v,u]))
                for u,v in zip(*np.nonzero(Q>0)))

    def objective(b):
        value, g = pressure(Q, edges, b)
        return value-b @ j, g-j

    optimum = minimize(objective, np.zeros(len(j)), method="BFGS", jac=True,
                       options={"gtol": 2.e-11})
    H = -optimum.fun
    resid = np.max(abs(optimum.jac))
    assert resid < 1.e-6
    assert visible <= seq+1.e-10
    assert seq <= sigma+1.e-10 and H <= sigma+1.e-10
    assert order <= (2*n-3)*seq+1.e-10 and H <= order+1.e-9
    assert H <= trace+extra+1.e-9
    assert H <= refined+1.e-9 and refined <= order+1.e-10
    return dict(n=n, visible=visible, seq=seq, H=H, sigma=sigma, trace=trace,
                trace_bound=trace+extra, order_bound=order, refined_order=refined,
                order_uniform=(2*n-3)*seq, gradient_error=resid)


def multi_tests(rng):
    rows = []
    for step in (0., .1, .01, .001, .0001):
        W = np.zeros((4,4))
        for u,v in ((1,2), (2,3), (3,1)):
            W[u,v], W[v,u] = 2., 1.
            W[0,u], W[u,0] = 1., 1.
        W[0,1] += step
        row = multi(generator(W), [(0,1), (0,2), (0,3)])
        row["step"] = step
        rows.append(row)
    assert rows[0]["seq"] > .001 and abs(rows[0]["H"]) < 1.e-10
    assert 0 < rows[-1]["H"] < 1.e-5*rows[-1]["seq"]
    dense = []
    for _ in range(16):
        W = np.exp(rng.uniform(-1.2,1.2,(6,6)))
        np.fill_diagonal(W, 0)
        dense.append(multi(generator(W), [(0,1), (2,3)]))
    W = np.zeros((5,5))
    for u,v in ((0,1), (1,2), (2,3), (3,4), (0,2), (0,4)):
        W[u,v], W[v,u] = np.exp(rng.uniform(-1.2,1.2,2))
    forest = multi(generator(W), [(0,2),(0,4)])
    assert abs(forest["seq"]-forest["sigma"]) < 1.e-10
    assert abs(forest["H"]-forest["sigma"]) < 1.e-10
    return dict(star=rows, forest=forest, dense_tests=len(dense),
                dense_example=dense[0], max_gradient_error=max(
                    row["gradient_error"] for row in dense+rows+[forest]))


def five_states():
    W = np.zeros((5,5))
    for i,j in ((0,1), (0,2), (2,1)):
        W[i,j] = W[j,i] = 1.
    W[0,3], W[1,4] = 1., 2.
    W[3,0] = W[3,4] = W[4,3] = W[4,1] = 8/3
    Q = generator(W)
    row = single(Q)
    base = durations(Q, 0, 1, 0.)
    assert abs(row["a"]-log(7/5)) < 1.e-13
    assert np.max(abs(base[:,1]-.5)) < 1.e-13 and abs(row["gain"]) < 1.e-11
    for z in (0., 1., 3., 10.):
        L1 = 1/(1+z/2)
        L2 = 1/((1+3*z/8)*(1+z/8))
        U = durations(Q, 0, 1, z)[:,0]
        assert np.max(abs(U-np.array([L1/2+L2/3,L1/2+2*L2/3]))) < 1.e-13
    asym = pressure(Q, [(0,1)], [3.])[0]-pressure(Q, [(0,1)], [row["a"]-3.])[0]
    assert abs(asym) > 1.e-6
    return dict(edge=row, means=base[:,1].tolist(), variances=base[:,2].tolist(),
                reflection_defect_at_3=asym)


def finite_chain(L, a, scale, e=None, negative=False):
    """Use high precision for the finite full matrix when M/epsilon is large."""
    upper, b, x, _ = (envelope(a, L) if e is None else split_explicit(a-e, e, L))
    if negative:
        upper, b, x, _ = faster(a-e, e, L)
    with mp.workdps(52):
        eps = mp.power(10, -scale)
        M, delta = 1/eps, eps**4
        n, r = L+3, mp.exp(a if e is None else mp.mpf(a)-e)
        W = mp.zeros(n,n)
        # 0=u, 1=v, 2=f. All reverse rates on the two hidden paths are delta.
        paths = ([(0,2,1), (2,1,1), (1,3,r), (n-1,0,eps)] if negative else
                 [(1,2,r), (2,0,1), (0,3,1), (n-1,1,eps)])
        for u,v,w in paths:
            W[u,v], W[v,u] = w, delta
        for u in range(3,n-1):
            W[u,u+1], W[u+1,u] = eps, delta
        for i in range(2,n):
            W[i,i] = -sum(W[i,k] for k in range(n))
        U = W[:2,2:] * (-W[2:,2:])**(-1) * W[2:,:2]
        if e is None:
            W[0,1], W[1,0] = M*r*U[0,1]/U[1,0], M
        else:
            Av = 1/mp.expm1(e)
            W[0,1], W[1,0] = (r-1)*U[0,1]*(Av+1), (1-1/r)*U[1,0]*Av
        for i in (0,1):
            W[i,i] = -sum(W[i,k] for k in range(n))
        ratio = W[0,1]*U[1,0]/(W[1,0]*U[0,1])
        assert abs(mp.log(ratio)-a) < mp.mpf("1e-44")
        B = W.T
        for k in range(n):
            B[n-1,k] = 1
        pi = mp.lu_solve(B, mp.matrix([0]*(n-1)+[1]))
        j = pi[0]*W[0,1]-pi[1]*W[1,0]
        assert abs((pi[1]*U[1,0]-pi[0]*U[0,1])/j-1) < mp.mpf("1e-30")
        T = W.copy()
        T[0,1] *= mp.exp(-b)
        T[1,0] *= mp.exp(b)
        spec = mp.eig(T, left=False, right=False)
        theta = max(spec, key=mp.re)
        assert abs(mp.im(theta)) < mp.mpf("1e-32")
        theta = mp.re(theta)
        certificate = float((b-theta/j)/a)
        assert certificate < 1+upper/a+1.e-12
        return dict(a=a, L=L, scale=scale, epsilon=float(eps),
                    p=float(W[0,1]), q=float(W[1,0]), j=float(j), b=b,
                    d_actual=float(mp.log(pi[1]*U[1,0]/(pi[0]*U[0,1]))),
                    e_actual=float(mp.log(pi[0]*W[0,1]/(pi[1]*W[1,0]))),
                    lambda_b=float(theta), j_over_eps=float(j/eps),
                    j_limit=float((r-1)/L/(r if negative else 1)), lambda_over_eps=float(theta/eps),
                    lambda_limit=x-1, certificate=certificate,
                    supremum=1+upper/a)


def sharp_tests():
    rows = []
    for L in (1, 3, 6):
        for a in (.55, log(2), 1.):
            scales = (1, 2, 3, 4, 5, 6) if a == 1. else (2, 4, 6)
            group = [finite_chain(L, a, k) for k in scales]
            final = group[-1]
            assert abs(final["supremum"]-final["certificate"]) < 1.e-4
            assert abs(final["j_over_eps"]-final["j_limit"]) < 1.e-4
            assert abs(final["lambda_over_eps"]-final["lambda_limit"]) < 1.e-4
            rows.extend(group)
    return rows

def split_explicit(d, e, L):
    """Use the analytic positive scale root and bisect the remaining KKT equation."""
    A, Av = 1/expm1(d), 1/expm1(e)
    V, Vv, W = 2*A+1, 2*Av+1, 4*Av*(Av+1)
    P = V+Vv

    def alpha(s):
        ell = V-2*s
        return (P*ell+sqrt(P*P+W*(ell*ell-1)))/(1+V*V+2*V*Vv)

    lo, hi = 0., min(A, 1.)
    for _ in range(75):
        s = (lo+hi)/2
        if s == lo or s == hi:
            break
        test = ((L+1)*log1p((1-s)/A)+log((A-s)/A)
                -2*log(alpha(s))-d)
        if test > 0:
            lo = s
        else:
            hi = s
    s = lo
    scale = alpha(s)
    t = (scale*scale*W)/(2*(sqrt(1+scale*scale*W)+1))
    x = 1+(1-s)/A
    eta = x**(L+1)/scale
    b = (L+1)*log1p((1-s)/A)+log((1+Av)/t)
    K = D(1+t,scale*(1+Av))+D(t,scale*Av)
    gain = K+gain_cost(d,L,s,scale)
    assert abs(gain-split_gain(d,e,L)) < 1.e-8
    assert abs(b-L*(1-s)-d-e-gain) < 1.e-10
    p, q = expm1(d)*(1+Av), expm1(d)*Av
    assert abs((p*exp(-b)+x**(-L))*eta-p-1) < 1.e-9
    assert abs((q*exp(b)+exp(d))/eta-q-exp(d)) < 1.e-9
    return gain, b, x, s


def fixed_tests():
    rows = []
    for d in (.55, log(2), 1., 1.5):
        for e in (.15, .8, 2.):
            for L in (1, 3, 6):
                for scale in (2,6):
                    row = finite_chain(L,d+e,scale,e=e)
                    assert abs(row["d_actual"]-d) < 1.e-12
                    assert abs(row["e_actual"]-e) < 1.e-12
                    if scale == 6:
                        assert abs(row["supremum"]-row["certificate"]) < 1.e-4
                    rows.append(row)
    return rows


def critical_tests():
    """Compare three large-size formulas using high precision at the upper endpoint."""
    rows = []
    with mp.workdps(78):
        for a,kind in ((mp.mpf(".55"),"below"),(mp.log(2),"critical"),
                       (mp.mpf(".8"),"above")):
            A = 1/mp.expm1(a)
            if kind=="critical":
                A = mp.mpf(1)
            C = 1+A
            V = A+C

            def rel(x,y):
                return x*mp.log(x/y)-x+y if x else y

            def G(s):
                alpha = 1-2*s/V
                return rel(C-s,alpha*C)+rel(A-s,alpha*A)

            for L in (30, 120, 450):
                lo,hi = mp.mpf(0),min(A,mp.mpf(1))
                for _ in range(245):
                    s = (lo+hi)/2
                    l = (L+1)*mp.log((C-s)/A)+mp.log((A-s)/C)
                    if l > 2*mp.log(1-2*s/V):
                        lo=s
                    else:
                        hi=s
                s = lo
                value = G(s)+L*rel(C-s,A)
                if kind=="above":
                    error = L*rel(1,A)+mp.log(V/C)-value
                    predicted = A**(L+1)*C/V**2
                else:
                    error = G(1)-value
                    if kind=="critical":
                        w = mp.lambertw(mp.mpf(2)*L/9)
                        predicted = (w*w/2+w)/L
                    else:
                        c = mp.log((1-2/V)**2*C/(A-1))
                        predicted = A*c*c/(2*L)
                rows.append(dict(regime=kind,L=L,deficit=float(error),
                                 leading=float(predicted),ratio=float(error/predicted)))
                if L==450:
                    assert abs(error/predicted-1)<.04
    return rows

def faster(d, e, L):
    """Directional sharp bound for a negative optimal spectral parameter."""
    A = 1/expm1(d)
    C, V = A+1, 2*A+1
    if e > 0:
        Av = 1/expm1(e)
        Vv, W = 2*Av+1, 4*Av*(Av+1)
        P = V+Vv

    def alpha(s):
        if e==0:
            return 1+2*s/V
        ell = V+2*s
        return (P*ell+sqrt(P*P+W*(ell*ell-1)))/(1+V*V+2*V*Vv)

    def cost(s):
        scale = alpha(s)
        K = 0.
        if e>0:
            t = (scale*scale*W)/(2*(sqrt(1+scale*scale*W)+1))
            K = D(1+t,scale*(1+Av))+D(t,scale*Av)
        return K+gain_cost(d,0,-s,scale)+L*D(A+s,C)

    if L==0:
        return 0.,d+e,1.,0.
    lo, hi = 0.,1.
    for _ in range(75):
        s = (lo+hi)/2
        if s == lo or s == hi:
            break
        test = ((L+1)*log1p(-(1-s)/C)+log((C+s)/A)-2*log(alpha(s)))
        if test < 0:
            lo = s
        else:
            hi = s
    s = lo
    opt = minimize_scalar(cost, method="bounded", bounds=(0.,1.),
                          options={"xatol":1.e-13})
    scale = alpha(s)
    eta = (C+s)/(scale*A)
    x = (A+s)/C
    if e>0:
        t = (scale*scale*W)/(2*(sqrt(1+scale*scale*W)+1))
        b = log(scale*(1+Av)*eta/t)
    else:
        b = log(eta)
    gain = cost(s)
    assert abs(opt.fun-gain)<1.e-8 and abs(gain-(b+L*(1-s)-d-e))<1.e-8
    assert gain < d+1.e-10 and 0 < b < d+e
    return gain, b, x, s


def faster_tests():
    rows = []
    for a in (.12, log(2), 1.3, 3., 6.):
        for L in (1, 3, 6, 30):
            values = [faster(d,a-d,L)[0] for d in np.linspace(.1*a,.99*a,11)]
            assert np.all(np.diff(values)>0)
            assert values[-1]<faster(a,0,L)[0]<envelope(a,L)[0]
    for d in (.55, log(2),1.,1.5):
        for L in (1,3,6):
            for scale in (2,6):
                row = finite_chain(L,d+.4,scale,e=.4,negative=True)
                assert abs(row["d_actual"]-d) < 1.e-12
                assert abs(row["e_actual"]-.4) < 1.e-12
                assert row["lambda_b"]<0
                if scale == 6:
                    assert abs(row["supremum"]-row["certificate"])<1.e-4
                rows.append(row)
    return rows


def fast_scaling():
    rows = []
    c = 3*log(3)-2*log(2)
    for L in (10,60,300,1000,3000,10000,30000):
        a0 = sqrt(2*c*L)
        test = minimize_scalar(lambda a: -faster(a,0,L)[0]/a,method="bounded",
                               bounds=(a0/2,1.5*a0),options={"xatol":1.e-8})
        rows.append(dict(L=L, a=test.x, ratio=1-test.fun,
                         relative_affinity=test.x/a0,
                         relative_deficit=(1+test.fun)/sqrt(2*c/L)))
    assert abs(rows[-1]["relative_deficit"]-1)<.01
    assert abs(rows[-1]["relative_affinity"]-1)<.01
    return rows

def mixed_routes(L, d, e, eps, beta, gamma):
    """Internal routes of Theorem 3, with endpoint rates chosen by hitting probabilities."""
    W = np.zeros((L+3,L+3))
    r = exp(d)
    Av = 1/expm1(e)
    W[0,1], W[1,0] = (r-1)*(1+Av), (r-1)*Av
    su = (1-gamma)/(1-gamma**(L+1))
    sv = gamma**L*su
    ku, kv = gamma/(1+gamma), 1/(1+gamma)
    W[0,3], W[0,2] = (1-eps)/su, eps/ku
    W[1,-1], W[1,2] = r*(1-beta)/sv, r*beta/kv
    W[2,0], W[2,1] = 1., gamma
    for i in range(3,L+3):
        W[i,i+1 if i<L+2 else 1] = eps
        W[i,i-1 if i>3 else 0] = eps*gamma
    return generator(W)


def positive_gain(Q, d, e):
    """Invert the two-endpoint determinant for b on the nonnegative-root branch."""
    p, q = Q[0,1], Q[1,0]
    a = d+e
    I = np.eye(len(Q)-2)
    G0 = np.linalg.inv(-Q[2:,2:])
    H = Q[:2,2:]
    V = Q[2:,:2]
    U0 = H @ G0 @ V
    assert abs(U0[0,1]-1)+abs(U0[1,0]-exp(d)) < 1.e-9
    j = expm1(d)/(2+(H @ G0).sum())

    def test(x):
        theta = x*j
        G = np.linalg.inv(theta*I-Q[2:,2:])
        U = H @ G @ V
        diff = theta*(H @ G0 @ G @ V)
        D0 = p+U0[0,1]+theta+diff[0,0]
        D1 = q+U0[1,0]+theta+diff[1,1]
        B = D0*D1-p*q-U[0,1]*U[1,0]
        b = log((B+sqrt(B**2-4*p*q*U[0,1]*U[1,0]))/(2*q*U[0,1]))
        return b-x-a

    optimum = minimize_scalar(lambda x: -test(x),method="bounded",bounds=(0.,50.),
                              options={"xatol":1.e-12})
    assert optimum.x < 49.
    return -optimum.fun, a-optimum.fun+optimum.x, j


def timed_binary(Q, d, e, gain, b):
    """Independent high-precision, full-state calculation with a time cutoff of one."""
    with mp.workdps(72):
        n = len(Q)
        T = mp.matrix(Q.tolist())
        for i in range(n):
            T[i,i] = -sum(T[i,k] for k in range(n) if k!=i)
        p,q = T[0,1], T[1,0]
        M = T.T
        for i in range(n):
            M[n-1,i] = 1
        pi = mp.lu_solve(M, mp.matrix([0]*(n-1)+[1]))
        j = pi[0]*p-pi[1]*q
        assert abs(mp.log(pi[0]*p/(pi[1]*q))-e) < 1.e-11
        tilt = T.copy()
        tilt[0,1] *= mp.exp(-b)
        tilt[1,0] *= mp.exp(b)
        theta = max(mp.eig(tilt, left=False, right=False), key=mp.re)
        actual_gain = b-mp.re(theta)/j-d-e
        assert abs(actual_gain-gain)<1.e-9
        T[0,1], T[1,0] = 0,0
        G = (-T)**(-1)
        K = G-mp.expm(T)*G
        pp,pm = K[1,0]/G[1,0], K[0,1]/G[0,1]
        assert 0 < min(pp,pm) <= max(pp,pm) < 1
        Kp,Km = p*G[1,0], q*G[0,1]
        assert abs(mp.log(Kp/Km)-d-e)<1.e-11

        def binary(x,y):
            return x*mp.log(x/y)+(1-x)*mp.log((1-x)/(1-y))

        correction = (pi[0]*p*Kp*binary(pp,pm)+pi[1]*q*Km*binary(pm,pp))/j
        return dict(n=n, d=d, xi=e, j=float(j), b=b, gain=float(actual_gain),
                    p_plus=float(pp), p_minus=float(pm), H_over_B=1+gain/(d+e),
                    lower_timed_over_H=float((d+e+correction)/(d+e+gain)))


def timed_tests():
    d, e = .6, .4
    gamma = .15
    positive, zero = [], []
    target = .025
    for L in (1,3):
        for k in (3, 6, 10, 14):
            eps = 10.**(-k)

            def model(beta):
                return mixed_routes(L,d,e,eps,beta,gamma)

            beta = brentq(lambda mix: positive_gain(model(mix),d,e)[0]-target,
                          eps, 1-eps, xtol=1.e-14)
            Q = model(beta)
            gain,b,j = positive_gain(Q,d,e)
            assert abs(gain-target) < 1.e-10
            row = timed_binary(Q,d,e,gain,b)
            assert abs(row["j"]/j-1)<1.e-9
            assert row["p_minus"] <= eps*(2+gamma)
            row.update(beta=beta,eps=eps,gamma=gamma)
            positive.append(row)
    for k in (3, 6, 10, 14):
        eps = 10.**(-k)
        W = np.zeros((5,5))
        Av = 1/expm1(e)
        W[0,1], W[1,0] = expm1(d)*(1+Av), expm1(d)*Av
        weights_u = np.array([(1-eps)/(1+eps),eps,eps*(1-eps)/(1+eps)])
        weights_v = np.array([eps/(1+eps),1-eps,eps**2/(1+eps)])
        W[0,2:], W[1,2:] = 2*weights_u, 2*exp(d)*weights_v
        W[2:,0] = W[2:,1] = .5*np.array([1,eps,eps**2])
        duration = np.array([1.,1/eps,1/eps**2])
        assert abs((weights_u @ duration)/(weights_v @ duration)-1.) < 1.e-12
        row = timed_binary(generator(W),d,e,0.,d+e)
        assert row["p_plus"] <= 2*eps
        row.update(eps=eps)
        zero.append(row)
    return dict(positive_gain=positive,zero_gain=zero)

def negative_gain(Q, d, e):
    """Evaluate the negative root with the endpoint equations, then optimize in b."""
    G0 = np.linalg.inv(-Q[2:,2:])
    H, V = Q[:2,2:], Q[2:,:2]
    U0 = H @ G0 @ V
    I = np.eye(len(Q)-2)
    p,q = Q[0,1],Q[1,0]
    j = expm1(d)/(2+(H @ G0).sum())
    cutoff = -max(np.linalg.eigvals(Q[2:,2:]).real)/j
    assert abs(U0[0,1]-1)+abs(U0[1,0]-exp(d))<1.e-9

    def test(b):
        def secular(x):
            theta = x*j
            G = np.linalg.inv(theta*I-Q[2:,2:])
            U = H @ G @ V
            diff = theta*H @ G0 @ G @ V
            du = p+U0[0,1]+theta+diff[0,0]
            dv = q+U0[1,0]+theta+diff[1,1]
            return max(0,du)*max(0,dv)-(p*exp(-b)+U[0,1])*(q*exp(b)+U[1,0])
        x = brentq(secular,-cutoff*(1-1.e-9),0.,xtol=1.e-14)
        return b-x-d-e

    opt = minimize_scalar(lambda b:-test(b),method="bounded",bounds=(0.,d+e),
                          options={"xatol":1.e-12})
    return -opt.fun,opt.x,j


def negative_mixed_tests():
    result = []
    d,e,gamma = .6,.4,.15
    target = .015
    for k in (3,6,10,14):
        eps = 10.**(-k)

        def model(beta):
            Q = mixed_routes(1,d,e,eps,beta,gamma)
            W = Q[np.ix_([1,0,2,3],[1,0,2,3])].copy()
            np.fill_diagonal(W,0)
            W[0,1], W[1,0] = Q[0,1],Q[1,0]
            W[0,2:] /= exp(d)
            W[1,2:] *= exp(d)
            return generator(W)

        beta = brentq(lambda mix:negative_gain(model(mix),d,e)[0]-target,
                      eps,1-eps,xtol=1.e-14)
        Q = model(beta)
        gain,b,j = negative_gain(Q,d,e)
        assert abs(gain-target)<1.e-10 and b<d+e
        row = timed_binary(Q,d,e,gain,b)
        assert abs(row["j"]/j-1)<1.e-9
        assert row["p_plus"]<=eps*(2+gamma)
        row.update(beta=beta,eps=eps,gamma=gamma)
        result.append(row)
    return result

def plot(sharp, timed):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.patches import FancyArrowPatch
    plt.rcParams.update({"font.size": 8, "axes.labelsize": 9, "axes.linewidth": .7,
                         "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans",
                         "pdf.fonttype": 42, "axes.spines.top": False,
                         "axes.spines.right": False, "lines.linewidth": 1.5,
                         "axes.labelcolor": "#162539", "xtick.color": "#162539",
                         "ytick.color": "#162539", "text.color": "#162539"})
    ink, teal, orange, grey = "#203b61", "#00796c", "#bd4b1b", "#727982"
    colors = (ink, teal, orange)
    styles = ("-", "--", "-.")

    def finish(fig, name):
        for ext in ("pdf", "png"):
            fig.savefig(HERE/(name+"."+ext), dpi=320, bbox_inches="tight", pad_inches=.035)
        plt.close(fig)

    def style(ax):
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#d9dee4", linewidth=.48)
        ax.tick_params(length=2.5, width=.65, pad=2.5)

    fig, (ax,bx) = plt.subplots(2,1,figsize=(3.42,3.86))
    fig.subplots_adjust(hspace=.49,left=.145,right=.975,top=.98,bottom=.12)
    for p in (ax, bx):
        style(p)
    aa = np.linspace(.006,5.,300)
    ax.axvline(log(2), color=grey, linestyle=(0,(2,2)), lw=.85)
    ax.text(log(2)+.09, 5.37, r"$\log 2$", color=grey)
    for L,col,ls in zip((0,1,3,6),(grey,*colors),(":",*styles)):
        yy = [1+envelope(a,L)[0]/a for a in aa]
        ax.plot(aa, yy, color=col, ls=ls)
        ax.text(5.12, yy[-1], r"$n="+str(L+3)+"$", va="center", color=col)
    ax.set(xlim=(0.,5.96), ylim=(.77,6.14), xticks=range(6), yticks=(1,2,3,4,5,6),
           xlabel=r"Effective affinity $a$", ylabel=r"$\sup H/B$")
    nn = np.arange(3,79)
    for a,col,ls,lab in zip((.55,log(2),.80),colors,styles,
                           (r"$a=0.55$",r"$a=\log 2$",r"$a=0.80$")):
        yy = [envelope(a,int(n)-3)[0] for n in nn]
        bx.plot(nn, yy, color=col, ls=ls, label=lab)
    bx.set(xlim=(3,78), ylim=(-.03,1.95), xticks=(3,15,30,45,60,75),
           xlabel=r"Number of states $n$", ylabel=r"$\sup (H-B)/j$")
    bx.legend(frameon=False,loc="upper left",labelspacing=.32,
              handlelength=2.15,borderaxespad=.15,fontsize=7.5)
    finish(fig,"envelope")

    fig,(ax,bx) = plt.subplots(2,1,figsize=(3.45,3.55),
                              gridspec_kw={"height_ratios":[.88,1.]})
    fig.subplots_adjust(hspace=.19,left=.15,right=.97,top=.99,bottom=.13)
    ax.set(xlim=(-.075,1.075),ylim=(-.08,1.1))
    ax.axis("off")
    pts = {"u":(.05,.50),"v":(.95,.50),"f":(.5,.94),
           "x_1":(.24,.08),"x_2":(.50,.08),"x_3":(.76,.08)}
    for node,(x,y) in pts.items():
        color = ink if node in ("u","v") else (teal if node=="f" else orange)
        ax.scatter(x,y,s=216,c="white",edgecolors=color,lw=1.05,zorder=3)
        ax.text(x,y,"$"+node+"$",ha="center",va="center",color=color,zorder=4)
    for u,v,lab,xy,col in (
        ("v","f","r",(.75,.83),teal),("f","u","1",(.25,.83),teal),
        ("u","x_1","1",(.09,.21),orange),
        ("x_1","x_2",r"\varepsilon",(.37,.18),orange),
        ("x_2","x_3",r"\varepsilon",(.63,.18),orange),
        ("x_3","v",r"\varepsilon",(.91,.21),orange)):
        ax.add_patch(FancyArrowPatch(pts[u],pts[v],shrinkA=9,shrinkB=9,
                                    arrowstyle="-|>",color=col,mutation_scale=8,lw=1.1))
        ax.text(*xy,"$"+lab+"$",color=col,va="center",ha="center")
    for left,right,y,lab,dy in ((.05,.95,.535,r"p",.093),(.95,.05,.465,r"q",-.09)):
        ax.add_patch(FancyArrowPatch((left,y),(right,y),shrinkA=9,shrinkB=9,
                                    arrowstyle="-|>",color=ink,mutation_scale=8,lw=1.15))
        ax.text(.5,y+dy,"$"+lab+"$",color=ink,va="center",ha="center")
    style(bx)
    for L,col,marker in zip((1,3,6),colors,("o","s","^")):
        group = [row for row in sharp if row["a"]==1. and row["L"]==L]
        cap = group[0]["supremum"]
        bx.hlines(cap,1.,6.08,color=col,linestyle=(0,(3,2)),lw=.85)
        bx.plot([row["scale"] for row in group],[row["certificate"] for row in group],
                marker=marker,color=col,mfc="white",ms=4.1,lw=1.2,mew=1.1)
        bx.text(6.22,cap,r"$n="+str(L+3)+"$",color=col,va="center")
    bx.set(xlim=(.85,7.25),ylim=(.99,2.12),xticks=range(1,7),
           yticks=(1.,1.25,1.5,1.75,2.),xlabel=r"$-\log_{10}\varepsilon$",
           ylabel=r"Lower bound on $H/B$")
    finish(fig,"routes")

    fig,ax = plt.subplots(figsize=(3.42,1.95))
    fig.subplots_adjust(left=.15,right=.98,top=.98,bottom=.24)
    style(ax)
    all_rows = timed["positive_gain"] + timed["zero_gain"]
    for n,col,ls,marker in zip((4,6,5),colors,styles,("o","s","^")):
        group = [row for row in all_rows if row["n"]==n]
        X = [-log(row["eps"])/log(10.) for row in group]
        Y = [row["lower_timed_over_H"] for row in group]
        ax.plot(X, Y, color=col, marker=marker, ms=4, mfc="white", mew=1.1, lw=1.25, ls=ls)
        ax.text(14.45, Y[-1], r"$n="+str(n)+"$", color=col, va="center")
    ax.set(xlim=(2.4,16.8), ylim=(.9,11.55), xticks=(3,6,10,14),
           yticks=(1,3,5,7,9,11), xlabel=r"$-\log_{10}\epsilon$",
           ylabel=r"Lower bound on $\sigma_\mathrm{OT}/H$")
    finish(fig,"record")

    fig,ax = plt.subplots(figsize=(3.42,1.98))
    fig.subplots_adjust(left=.15,right=.98,top=.96,bottom=.24)
    style(ax)
    aa = np.linspace(.01,12.,170)
    for L,col,ls in zip((1,3,6,None),(*colors,grey),(*styles,":")):
        yy = [1+(gain_cost(a,0,-1.) if L is None else faster(a,0,L)[0])/a for a in aa]
        ax.plot(aa,yy,color=col,ls=ls)
        lab = r"$n=\infty$" if L is None else r"$n="+str(L+3)+"$"
        ax.text(12.18,yy[-1],lab,color=col,va="center")
    ax.set(xlim=(0,14.2),ylim=(.986,1.914),xticks=range(0,13,2),
           yticks=(1.,1.2,1.4,1.6,1.8),xlabel=r"Effective affinity $a$",
           ylabel=r"$\sup H/B$ for $\mu_1<\mu_2$")
    finish(fig,"branch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="regenerate both figures")
    args = parser.parse_args()
    rng = np.random.default_rng(SEED)
    results = dict(seed=SEED, versions=dict(numpy=np.__version__, scipy=scipy.__version__,
                                            mpmath=mp.__version__),
                   scalar=scalar_checks(), single=single_tests(rng),
                   five=five_states(), multi=multi_tests(rng), sharp=sharp_tests(),
                   fixed=fixed_tests(), critical=critical_tests(), timed=timed_tests(),
                   faster=faster_tests(), scaling=fast_scaling(),
                   faster_timed=negative_mixed_tests())
    if args.plot:
        plot(results["sharp"], results["timed"])
    with (HERE/"checks.json").open("w", encoding="utf8") as stream:
        json.dump(results, stream, indent=2, allow_nan=False, default=float)
        stream.write("\n")
    print("All checks passed. Full results in checks.json.")
    print("Envelope:", results["scalar"]["tests"], "independent minimizations.")
    print("Single edge:", results["single"]["tests"], "networks.",
          "Maximum errors:", results["single"]["maxima"])
    print("Multiple edges: maximum gradient error",results["multi"]["max_gradient_error"])
    print("Bidirectional sharpness tests:", len(results["sharp"]))
    print("Fixed flux ratio tests:", len(results["fixed"]))
    print("Faster-reversal tests:",len(results["faster"]))
    print("Two-bin tests:",sum(len(x) for x in results["timed"].values()) + len(results["faster_timed"]))
    for row in results["sharp"]:
        if row["scale"] == 6 and row["a"] == 1:
            print(f"n={row['L']+3}, a=1, epsilon=1e-6, certificate="
                  f"{row['certificate']:.10f}, supremum={row['supremum']:.10f}")


if __name__ == "__main__":
    main()
