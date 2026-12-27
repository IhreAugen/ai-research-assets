"""Reconstruct a pump from P and J. Check it against the forward equation.

The reference quadratures and the count-preserving pulse tests use arbitrary
precision. Numerical root fits do not certify an exact match or a minimum.
"""
from pathlib import Path
import csv
import json
from itertools import permutations
from fractions import Fraction as F

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root

BASE = Path(__file__).resolve().parent
EDGES = [(0, 1), (1, 2), (2, 0)]
C = np.ones(3)/3
R = np.array([1/2, 3/4, 1/3])
LAMBDA = (2*R**2/(1-R**2))/3


def table(file, rows):
    with (BASE/file).open("w", encoding="utf8", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def observed_bound(P, J, B, pi=C):
    """Per-edge lower bound with an activity ceiling. Inputs must be feasible."""
    D = -np.linalg.slogdet(P)[1]
    L = min(B, D/2)
    err = D*(-np.expm1(-D))
    if min(pi) > L:
        err = min(err, L**2/(min(pi)-L))
    h = np.array([pi[i]*P[i,j]+pi[j]*P[j,i] for i,j in EDGES])
    lower = np.maximum(abs(J), h-err)
    upper = h+err
    total = min(L, sum(upper))
    if sum(lower) > total+1e-13 or min(upper) < abs(J):
        raise ValueError("inconsistent traffic intervals")
    a, b = 0., max(upper)
    for _ in range(90):
        x = (a+b)/2
        if np.clip(x, lower, upper).sum() < total:
            a = x
        else:
            b = x
    acts = np.clip(b, lower, upper)
    return (0. if J == 0 else float((2*J*np.arctanh(J/acts)).sum())), acts, err


def recover(P, J, pi=C):
    """Invert the specified order. Recompute the entire matrix to test it."""
    p = np.array(pi, dtype=float)
    y2 = P[2,1]
    x2 = (J+p[2]*y2)/(p[1]+J)
    xx = [P[0,1]/(1-x2), x2, P[2,0]/(1-y2)]
    M, KK = np.eye(3), []
    for (i,j), x in zip(EDGES, xx):
        y = (p[i]*x-J)/p[j]
        trans = np.eye(3)
        trans[i,i],trans[i,j],trans[j,i],trans[j,j] = 1-x,x,y,1-y
        k = -np.log1p(-x-y)+np.log1p(-J/p[i])/2+np.log1p(J/p[j])/2
        KK.append(k)
        M = M @ trans
        p[i] -= J
        p[j] += J
    return np.array(KK), np.max(abs(M-P))


def formula(J):
    """Starred and equal-ratio pumps, integrated in the mass coordinate."""
    c = mp.mpf(1)/3
    v = [mp.mpf(1)/2,mp.mpf(3)/4,mp.mpf(1)/3]
    la = [2*s**2/(1-s**2)/3 for s in v]
    p = [c,c,c]
    data, U = [], mp.mpf(0)
    for e,(i,j) in enumerate(EDGES):
        l, h = p[i],p[j]
        def w(q):
            return (1/(l-q)+1/(h+q))/2
        def r(q):
            z = la[e]*w(q)
            return mp.sqrt(z/(2+z))
        K = mp.quad(lambda q: w(q)/r(q), [0,J])
        A = mp.quad(lambda q: 1/r(q), [0,J])
        sigma = mp.quad(lambda q: 2*mp.atanh(r(q)), [0,J])
        I = (mp.log1p(J/h)-mp.log1p(-J/l))/2
        U += I
        data.append((l,h,K,A,sigma,I))
        p[i] -= J
        p[j] += J
    D = sum(x[2] for x in data)
    rounds = [9*J/10, J/10]
    U2 = sum(2*mp.atanh(3*s)+mp.log1p(3*s) for s in rounds)
    equal_r = U2/D
    B = 3*J/equal_r
    out = {}
    for name in ["star","equal_one","equal"]:
        M = mp.eye(3)
        for s in (rounds if name=="equal" else [J]):
            p = [c,c,c]
            for e,(i,j) in enumerate(EDGES):
                l,h = p[i],p[j]
                I = (mp.log1p(s/h)-mp.log1p(-s/l))/2
                K = data[e][2] if name=="star" else I/(equal_r if name=="equal" else U/D)
                d = mp.exp(-K)*mp.sqrt((l-s)*(h+s)/(l*h))
                x,y = (h+s-d*h)/(l+h),(l-s-d*l)/(l+h)
                T = mp.eye(3)
                T[i,i],T[i,j],T[j,i],T[j,j] = 1-x,x,y,1-y
                M = M*T
                p[i] -= s
                p[j] += s
        assert abs(mp.log(mp.det(M))+D) < mp.mpf('1e-44')
        assert mp.norm(mp.matrix([c,c,c]).T*M-mp.matrix([c,c,c]).T) < mp.mpf('1e-44')
        out[name] = np.array(M.tolist(), float)
    return data, D, B, equal_r, out, U/D


def integrate(J, order, equal_r=None, rounds=(1.,)):
    """Independent forward ODE for P, six directed counts, and EP."""
    y = np.r_[np.eye(3).ravel(),np.zeros(7)]
    for e,frac in [(e,frac) for frac in rounds for e in order]:
        a,b = EDGES[e]
        def rhs(t, y):
            P = y[:9].reshape(3,3)
            p = C@P
            w = .5*(1/p[a]+1/p[b])
            z = w*LAMBDA[e]
            r = equal_r if equal_r is not None else np.sqrt(z/(2+z))
            k = np.zeros((3,3))
            k[a,b],k[b,a] = J*(1/r+1)/(2*p[a]),J*(1/r-1)/(2*p[b])
            k -= np.diag(k.sum(1))
            flux = p[:,None]*k
            counts = np.array([[flux[i,j],flux[j,i]] for i,j in EDGES])
            return frac*np.r_[(P@k).ravel(),counts.ravel(),J*2*np.arctanh(r)]
        sol = solve_ivp(rhs,(0,1),y,method="DOP853",rtol=3e-13,atol=2e-15)
        assert sol.success
        y = sol.y[:,-1]
    return y[:9].reshape(3,3),y[9:-1].reshape(3,2),y[-1]


def leakage_protocol(J, z, u, eps, steps=10):
    """Five strokes with small conductances on both inactive edges.

    z[0:3] scale the nominal net transfers, z[3:6] scale inverse
    flux ratios, and z[6] is the first share of the last stroke.
    """
    t = z[6]
    inputs = [(2,t),(0,1.),(2,u),(1,1.),(2,1-t-u)]
    position = np.zeros(3)
    y = np.r_[np.eye(3).ravel(),np.zeros(8)]
    starts = [(1/3,1/3),(1/3+J,1/3),(1/3+J,1/3-J)]
    for e, share in inputs:
        a,b = EDGES[e]
        l,h = starts[e]
        def rhs(x,y):
            M = y[:9].reshape(3,3)
            p = C@M
            q = J*(position[e]+share*x)
            w = (1/(l-q)+1/(h+q))/2
            v = z[3+e]*np.sqrt(1+2/(LAMBDA[e]*w))
            k = np.zeros((3,3))
            k[a,b] = (J*z[e]*(v+1)/2)/p[a]
            k[b,a] = (J*z[e]*(v-1)/2)/p[b]
            beta = np.ones(3)
            beta[b] = k[a,b]/k[b,a]
            beta /= beta.sum()
            for m,(i,j) in enumerate(EDGES):
                if e != m:
                    k[i,j],k[j,i] = eps*J*beta[j],eps*J*beta[i]
            k -= np.diag(k.sum(1))
            assert max(abs((beta[:,None]*k-k.T*beta[None,:]).ravel())) < 1e-14
            F = p[:,None]*k
            counts = np.array([[F[i,j],F[j,i]] for i,j in EDGES])
            entropy = sum((f-g)*np.log(f/g) for f,g in counts if f>0 and g>0)
            return share*np.r_[(M@k).ravel(),counts.ravel(),entropy,counts.sum()]
        for i in range(steps):
            x,ds = i/steps,1./steps
            k1 = rhs(x,y)
            k2 = rhs(x+ds/2,y+k1*ds/2)
            k3 = rhs(x+ds/2,y+k2*ds/2)
            k4 = rhs(x+ds,y+k3*ds)
            y += ds*(k1+2*k2+2*k3+k4)/6
        position[e] += share
    return y[:9].reshape(3,3),y[9:15].reshape(3,2),y[-2],y[-1]


def invariants(P):
    S = C[:,None]*P
    return np.array([S[i,j]+S[j,i] for i,j in EDGES]+[sum(S[i,j]-S[j,i] for i,j in EDGES)])


def positive_examples(J, target, B, sigma):
    rows = []
    for u in [0.03,0.01,0.003,0.001,0.0003]:
        eps = u*u/8
        def residual(z):
            P,N,_,_ = leakage_protocol(J,z,u,eps)
            h = invariants(P)-invariants(target)
            return np.r_[(N[:,0]-N[:,1])/J-1,h[:3]/J,h[3]/J**2]
        fit = root(residual, np.r_[np.ones(6),2.5*u],tol=1e-10)
        assert max(abs(residual(fit.x))) < 2e-8
        P,N,s,a = leakage_protocol(J,fit.x,u,eps,steps=24)
        errP,errJ = np.max(abs(P-target)),np.max(abs(N[:,0]-N[:,1]-J))
        assert errP < 2e-13 and errJ < 2e-13 and a < B and s>sigma
        assert min(fit.x)>0 and u+fit.x[6]<1
        assert min(fit.x[3:6])>.9
        rows.append(dict(J=J,u=u,epsilon=eps,t=fit.x[6],t_over_u=fit.x[6]/u,
                         **{f"x{i+1}":x for i,x in enumerate(fit.x[:3])},
                         **{f"c{i+1}":x for i,x in enumerate(fit.x[3:6])},
                         max_kernel_error=errP,max_current_error=errJ,
                         slack=B-a,excess_per_J=(s-sigma)/J))
    return rows


def rational_checks():
    """Conservative constants used in the finite range theorem."""
    b = F(1,1000)
    m = F(1,3)-b
    assert 1/m < F(302,100)
    assert (F(1,3)+b)**-1 > F(299,100)
    assert 2/m < F(61,10)
    assert (4/m) < 13
    assert 13/(1-13*b) < 14
    assert 8/m**2 + 12/m < 111
    assert 4/m < F(121,10)
    assert (111+14*F(121,10))*b*F(27,10) < F(77,100)
    j = F(1,10000)
    assert 3*(b/m)*F(101,100)+j/m < F(1,100)
    assert (1+j/m) < F(101,100)
    assert F(302,299)*(F(100,49)+F(100,74)+F(100,32))<7
    assert F(302,100)*(F(100,49)+F(100,74)+F(100,32))<20
    assert F(100,51)+F(100,76)+F(300,103)>6
    assert F(3,2)*F(82,100)-28*j>F(122,100)
    assert F(122,100)*6>F(9,2)*F(100,74)
    assert 1/m**2 < 10
    assert (F(9,2)/(1+3*j))>4
    assert (F(1,100)*F(18,7)+F(1,2990))/(F(1,3)-F(1,100)) < F(9,100)
    assert F(18,7)-F(2,3)-F(1,4)-3*F(9,100)>F(138,100)
    assert F(18,7)+F(2,3)+F(1,4)+3*F(9,100)<4
    assert F(3,2)*F(138,100)*F(81,100)-F(77,100)-F(2,5)>F(1,2)
    assert F(302,32)**2 < 90
    assert F(3,2)*F(27,10)*F(101,100)**2 < 5
    assert 2-(450+45)*b > F(3,2)
    for r in [F(1,2),F(3,4),F(1,3)]:
        lam = 2*r**2/(1-r**2)/3
        for w in [F(299,100),F(302,100)]:
            for z in [(lam-F(1,2990))*w,lam*w+F(1,1000)]:
                assert (r-F(1,100))**2 < z/(2+z) < (r+F(1,100))**2
    # The difference of the first derivatives for two insertions of gate 3.
    v = [F(2),F(4,3),F(3)]
    d23,d31 = [F(9,2)*(1+v[a]*v[b]) for a,b in [(1,2),(2,0)]]
    assert d23/(d31-d23) == F(5,2)


def tighter_budget():
    """Keep all three K fixed. Cancellation in the budget needs extra digits."""
    mp.mp.dps = 60
    J = mp.mpf("0.0001")
    data,_,_,_,_,_ = formula(J)
    A0,S0 = sum(row[3] for row in data),sum(row[4] for row in data)
    rows = []
    X,W = mp.gauss_quadrature(20,"legendre")
    for text in ["0","0.00001","0.0001","0.00025","0.0005","0.00075","0.001"]:
        mu = mp.mpf(text)
        A,S,dA = mp.mpf(0),mp.mpf(0),mp.mpf(0)
        lambdas = []
        for start,(l,h,K,_,_,_) in zip([mp.mpf(2)/9,mp.mpf(6)/7,mp.mpf(1)/12],data):
            weights = [(1/(l-(x+1)*J/2)+1/(h+(x+1)*J/2))/2 for x in X]
            def quad(fun):
                return J/2*mp.fsum(w*fun(t) for w,t in zip(W,weights))
            def v(lam,w):
                return mp.sqrt(1+2/(mu+lam*w))
            lam = mp.findroot(lambda L: quad(lambda w: w*v(L,w))-K,start)
            lambdas.append(lam)
            assert start-mu/mp.mpf("2.99")-mp.mpf("1e-46") < lam <= start+mp.mpf("1e-46")
            assert abs(quad(lambda w: w*v(lam,w))-K)<mp.mpf("1e-46")
            A += quad(lambda w: v(lam,w))
            S += quad(lambda w: 2*mp.atanh(1/v(lam,w)))
            Z = [quad(lambda w: w**n/((mu+lam*w)**2*v(lam,w))) for n in [0,1,2]]
            dA -= Z[0]-Z[1]**2/Z[2]
        assert dA<0
        if mu==0:
            assert abs(A-A0)+abs(S-S0)<mp.mpf("1e-46")
        else:
            assert 0<S-S0<mu*(A0-A)
        result = [mu,*lambdas,A,S,A0-A if mu else 0,S-S0 if mu else 0,dA,-mu*dA]
        rows.append({k:mp.nstr(x,36) for k,x in zip(
            ["mu","lambda1","lambda2","lambda3","B","sigma","saved_activity","excess_entropy",
             "dB_dmu","dSigma_dmu"],result)})
    return rows


# Four signed loops in the flux variables, each made of two rectangles
# related by central inversion. They have the same oriented area.
# Coordinates are AB, BA, BC, CB, CA, AC in that order.
LOOPS = [(0,2), (2,4), (4,0), (3,1)]
RECT_A = (1,0,-1,0,-1,0,1,0)
RECT_B = (0,1,0,-1,0,-1,0,1)


def loop_checks():
    """Check the two vanishing moments, bracket coefficient and rank over Q."""
    for shape in (RECT_A, RECT_B):
        assert sum(shape) == sum(j*v for j,v in enumerate(shape)) == 0
    area = sum(F(RECT_A[i]*RECT_B[j],32**2) for i in range(8) for j in range(i+1,8))
    assert area == F(1,512)
    directions = [pair for i,j in EDGES for pair in ((i,j),(j,i))]
    rows = []
    for a,b in LOOPS:
        (i,j),(mid,k) = directions[a],directions[b]
        assert j == mid and len({i,j,k}) == 3
        v = [F(0)]*6
        v[directions.index((i,k))] = F(1)
        v[a] = v[b] = F(-1)
        net = [v[n]-v[n+1] for n in (0,2,4)]
        assert len(set(net)) == 1
        rows.append([net[0]]+[v[n]+v[n+1] for n in (0,2,4)])
    determinant = sum((-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4))
                      * rows[0][s[0]]*rows[1][s[1]]*rows[2][s[2]]*rows[3][s[3]]
                      for s in permutations(range(4)))
    assert abs(determinant) == 8


def split_cell(M, p, amounts):
    """Palindromic split of six flux amounts. Apply exact two-state blocks."""
    for e,half in [(0,2),(1,2),(2,1),(1,2),(0,2)]:
        a,b = EDGES[e]
        f,g = amounts[2*e]/half, amounts[2*e+1]/half
        l,h = p[a],p[b]
        q = f-g
        assert f>0 and g>0 and l>q and h>-q
        if q:
            trace = (-f*mp.log1p(-q/l)+g*mp.log1p(q/h))/q
        else:
            trace = f/l+g/h
        shrink = -mp.expm1(-trace)
        x,y = (q+shrink*h)/(l+h),(-q+shrink*l)/(l+h)
        assert 0<x<1 and 0<y<1
        for row in range(3):
            diff = x*M[row,a]-y*M[row,b]
            M[row,a] -= diff
            M[row,b] += diff
        p[a] -= q
        p[b] += q


def closure_example(ell,level):
    """Fit just the four independent entries with all directed counts fixed."""
    c = mp.mpf(1)/3
    kappa = mp.mpf(1)/50
    flux = [mp.mpf(1)/15,mp.mpf(1)/30]*3
    Q = mp.matrix([[-3,2,1],[1,-3,2],[2,1,-3]])/10
    target = mp.expm(Q)
    baseline = mp.log(2)/10
    repeats = int(64/ell**2)
    block = mp.eye(3)
    p = [c,c,c]
    split_cell(block,p,[f*(1-ell)/repeats for f in flux])
    assert max(abs(v-c) for v in p)<mp.mpf('1e-43')
    background = block**repeats
    def cells(z):
        for t,(a,b) in enumerate(LOOPS):
            for u,v in zip(RECT_A,RECT_B):
                w = flux.copy()
                w[a] += kappa*u
                w[b] += kappa*v*z[t]
                yield [f*ell/32 for f in w]
    def run(z):
        M = background.copy()
        p = [c,c,c]
        for amounts in cells(z):
            split_cell(M,p,amounts)
        return M
    def residual(*z):
        delta = run(z)-target
        return tuple(delta[i,j]*512/(kappa*ell)**2 for i in range(2) for j in range(2))
    zero = (0,)*4
    before = max(abs(t) for t in run(zero)-target)
    z = mp.findroot(residual,zero,tol=mp.mpf("1e-28"),maxsteps=14)
    # Recheck with the values actually printed in the table.
    params = [mp.nstr(t,28) for t in z]
    z = [mp.mpf(t) for t in params]
    err = max(abs(t) for t in run(z)-target)
    totals = [f*(1-ell) for f in flux]
    cost = baseline*(1-ell)
    for amounts in cells(z):
        totals = [x+y for x,y in zip(totals,amounts)]
        cost += sum((f-g)*mp.log(f/g) for f,g in zip(amounts[::2],amounts[1::2]))
    delta = max(abs(x-y) for x,y in zip(totals,flux))
    lower = F(3,5)*sum(F(1,3**(2*n)*(2*n-1)) for n in range(1,level+1))
    approx = mp.mpf(lower.numerator)/lower.denominator
    assert max(map(abs,z))<1 and err<mp.mpf('1e-30') and delta<mp.mpf('1e-40')
    assert 0<approx<baseline<cost
    return dict(ell=mp.nstr(ell,12),kappa="0.02",background_cells=repeats,
                strokes=5*(repeats+32),**{f"z{i+1}":x for i,x in enumerate(params)},
                before=mp.nstr(before,16),max_kernel_error=mp.nstr(err,16),
                max_directed_count_error=mp.nstr(delta,16),entropy=mp.nstr(cost,28),
                excess=mp.nstr(cost-baseline,20),level=level,
                lower_fraction=str(lower),lower_gap=mp.nstr(baseline-approx,16))


def closure_examples():
    loop_checks()
    with mp.workdps(55):
        rows = [closure_example(mp.mpf(1)/(4*n),n) for n in (1,2,4,8,16,32)]
        for r,s in zip(rows,rows[1:]):
            assert mp.mpf(r["excess"])>mp.mpf(s["excess"])
        return rows


def main():
    mp.mp.dps = 55
    rational_checks()
    pairs,kernels,scores,orders = [],[],[],[]
    maxerr = 0.
    points = sorted(set([float(f"{x:.11g}") for x in np.geomspace(1e-6,.08,38)]
                        + [1e-5, 1e-4, 1e-3, .005,.01,.02,.04,.075]))
    for J in points:
        j = mp.mpf(str(J))
        data,D,B,r_eq,k,r_one = formula(j)
        sig = sum(y[4] for y in data)
        A = sum(y[3] for y in data)
        eqsig = 6*j*mp.atanh(r_eq)
        assert A < B < D/2 and eqsig < sig
        s0,se,a,b,d = map(float,[sig,eqsig,A,B,D])
        for label in ["star","equal","equal_one"]:
            P = k[label]
            ratio = float(r_one if label=="equal_one" else r_eq)
            M,N,s = integrate(J,(0,1,2),None if label=="star" else ratio,
                              (.9,.1) if label=="equal" else (1.,))
            errs = [np.max(abs(P-M)),abs(N.sum()-(a if label=="star" else 3*J/ratio)),
                    abs(s-(s0 if label=="star" else 6*J*np.arctanh(ratio))),max(abs(N[:,0]-N[:,1]-J))]
            KK = [""]*3
            if label != "equal":
                KK,rec = recover(P,J)
                errs += [rec,abs(sum(KK)-d)]
            if label=="star":
                errs.append(max(abs(KK-np.array([float(z[2]) for z in data]))))
            assert max(errs) < 2e-12
            maxerr = max(maxerr,*errs)
            kernels.append(dict(J=J,protocol=label,**{f"P{i}{j}":P[i,j] for i in range(3) for j in range(3)},
                                K1=KK[0],K2=KK[1],K3=KK[2],A=N.sum(),sigma=s,max_error=max(errs)))
        lb,acts,err = observed_bound(k["star"],J,b)
        assert lb >= se-3e-12 and lb <= s0+3e-12
        pairs.append(dict(J=J,range_proved=int(J<=1e-4),D=d,B=b,A_star=a,slack_by_J2=float((B-A)/j**2),
                          equal_ratio=float(r_eq),sigma_star=s0,sigma_baseline=se,
                          gap_by_J=float((sig-eqsig)/j),interval_bound=lb,interval_radius=err,
                          lower_gap_by_J=(lb-se)/J,max_P_distance=np.max(abs(k["star"]-k["equal"]))))
        for e,values in enumerate(data):
            scores.append(dict(J=J,edge=e+1,**{name:mp.nstr(value,25) for name,value in
                                zip(["left","right","K","activity","entropy","integral_weight"],values)}))
        if J in (1e-4,.001,.01,.04):
            for seq in permutations(range(3)):
                M,N,s = integrate(J,seq)
                orders.append(dict(J=J,order="".join(str(x+1) for x in seq),activity=N.sum(),entropy=s,
                                   max_P_distance=np.max(abs(M-k["star"])),determinant=np.linalg.det(M)))
        if J==1e-4:
            leaks = positive_examples(J,k["star"],b,s0)
    table("pumps.csv",pairs)
    table("kernels.csv",kernels)
    table("strokes.csv",scores)
    table("orders.csv",orders)
    table("positive.csv",leaks)
    table("budget.csv",tighter_budget())
    splits = closure_examples()
    table("closure.csv",splits)
    info = dict(method="deterministic reference quadrature and independent forward equation",
                mp_digits_reference=55,mp_digits_budget=60,n_pairs=len(pairs),ode_runs=len(kernels),orders=len(orders),
                checked_constants=True,highest_max_abs_error=float(maxerr),strictly_positive_fits=len(leaks),
                loop_area="1/512",absolute_bracket_determinant=8,mp_digits_closure=55,
                count_preserving_fits=len(splits),
                closure_kernel_error=max(float(d["max_kernel_error"]) for d in splits),
                closure_count_error=max(float(d["max_directed_count_error"]) for d in splits),
                certified_star_range="0 < J <= 0.0001, closed gates allowed, B >= A_star",
                equal_balance_limit=np.log(42)-3*np.log(14/5))
    (BASE/"checks.json").write_text(json.dumps(info,indent=2)+"\n",encoding="utf8",newline="\n")
    print(json.dumps(info,indent=2))
    for d in pairs:
        if d["J"] in [1e-4,.001,.005,.01]:
            print(d)


if __name__ == "__main__":
    main()
