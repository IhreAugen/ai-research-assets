"""Six-state realizations of a stationary binary movie, plus a one-parameter optimization.

Run 'python six_state.py' for the exact checks (Python >=3.10, standard library).
Add --plot for the phase diagram (optional NumPy, Matplotlib). No data download.
The integer comparisons, matrix closures and flux ratios only use fractions.
The reported optimum and plotted thresholds use floating point arithmetic.
"""
from fractions import Fraction as F
from math import log, sqrt, atanh, isclose
from pathlib import Path
import argparse
import json

BASE = Path(__file__).resolve().parent


def six(d, g, s, t):
    """Return the row generator, conditional distribution, and local visible rates."""
    assert 0 < d < min(1, g) and 0 < s < 1 and d*d + s*s == 1
    k = d / (1+s)
    p = (1-(1+k)*t)/2
    r = (1-(1-k)*t)/2
    J = d-s*k*t
    left, right = 2*(g+d)/(1-k), 2*(g-d)/(1+k)
    down, up = (p*left-J)/t, (r*right+J)/t
    assert min(p, t, r, left, right, down, up) > 0
    vis = (1-d, s, 1+d)
    L = [[F(0)]*6 for _ in range(6)]
    for a, b in ((0, 3), (3, 0)):
        L[a][a+1], L[a+1][a] = left, down
        L[a+2][a+1], L[a+1][a+2] = right, up
        for i in range(3):
            L[a+i][b+2-i] = vis[i]
            L[a+i][a+i] = -sum(L[a+i])
    return L, (p,t,r), vis, J


def act(A, f):
    return [sum(x*y for x,y in zip(row, f)) for row in A]


def audit(d, g, s, t, U_expected, six_expected, noisy=False):
    """Check the full output law, not just dwell moments."""
    L, pi, b, J = six(d, g, s, t)
    rho = [a/2 for a in pi]*2
    assert sum(rho) == 1 and min(rho) > 0
    assert act(list(zip(*L)), rho) == [0]*6
    assert act(L, [1]*6) == [0]*6
    assert sum(a*x for a,x in zip(pi, b)) == 1
    T = [row[:3] for row in L[:3]]
    M = [row[3:] for row in L[:3]]
    assert [row[3:] for row in L[3:]] == T and [row[:3] for row in L[3:]] == M
    Q = [[u+v for u,v in zip(R,S)] for R,S in zip(T,M)]
    assert act(M,[1]*3) == list(b)
    assert act(M,b) == [s*s]*3
    assert act(Q,[1]*3) == [0]*3
    assert act(Q,b) == [2*(g+1)*(1-z) for z in b]
    if noisy:
        gamma, f, eta = F(50,41), F(100,41), F(3,5)
        c0, d0 = f*(1-eta)/2, f*(1+eta)/2
        assert 2*gamma + f == 2*(g+1)
        assert c0*d0 == s*s and gamma*f + 2*c0*d0 == 2*(g+1)

    # Six-state stationary traffic. Traverse all unordered microscopic edges.
    affinity = F(1)
    biased = balanced = 0
    total_rate = F(0)
    for i in range(6):
        for j in range(i+1,6):
            x, y = rho[i]*L[i][j], rho[j]*L[j][i]
            total_rate += x+y
            assert (x == 0) == (y == 0)
            if x == y:
                balanced += int(x > 0)
                continue
            assert abs(x-y) == J/2
            affinity *= max(x,y)/min(x,y)
            biased += 1
    assert (biased,balanced) == (6,1)
    U = (1+d)*(g+d)/((1-d)*(g-d))
    assert U == U_expected and affinity == six_expected**2
    # sigma = J*log(six_expected) and Ucost = d*log(U).
    ratio = d/J
    assert U**ratio.numerator > six_expected**ratio.denominator

    k = d/(1+s)
    D = g+d*k
    R = s*D/(d*(g+1))
    z = k*(g+1)*t/(D-(g+2*k*d-k*k)*t)
    assert 0 < z < 1 and (1+z)*U == (1-z)*six_expected
    assert J*(1+(k+2*R)*z) == d*(1+(k+R)*z)
    upper, improved = float(d)*log(U), float(J)*log(six_expected)
    return dict(delta=d, g=g, s=s, middle=t, pi=pi, stationary=rho, L=L, J=J,
                affinity_ratio_four=U, affinity_ratio_six=six_expected, powers=ratio,
                total_rate=total_rate, four=upper, six=improved, saving=upper-improved,
                relative_saving=(upper-improved)/upper, best_in_family=best(float(d),float(g)))


def zero(f, lo, hi):
    """Bisect a negative-to-positive sign change."""
    for i in range(80):
        mid = (lo+hi)/2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def data(d, g):
    s = sqrt(1-d*d)
    k = d/(1+s)
    A = atanh(d)+atanh(d/g)
    D = g+d*k
    R = s*D/(d*(g+1))
    return k, A, R, D


def margin(d,g):
    k,A,R,D = data(d,g)
    return A-1/R


def best(d,g):
    k,A,R,D = data(d,g)
    a, b = k+R, k+2*R
    def f(z):
        return (1+a*z)*(1+b*z)/(R*(1-z*z))-A-atanh(z)
    z = 0. if R*A <= 1 else zero(f,0.,1.)
    if z:
        assert abs(f(z)) < 1e-9
    t = z*D/(k*(g+1)+z*(g+2*k*d-k*k))
    cost = 2*d*(1+a*z)/(1+b*z)*(A+atanh(z))
    return dict(z=z, t=t, cost=cost, relative_saving=1-cost/(2*d*A))


def g_critical(d):
    hi = 3.
    while margin(d,hi) > 0:
        hi *= 2
    return zero(lambda g: -margin(d,g), d, hi)


def noisy_critical():
    k = zero(lambda u: 4*u/((1-u)*(1+3*u))
             -log((1+6*u+u*u)/(1-u)**2)/2, 0.16, 0.4)
    d = 2*k/(1+k*k)
    assert isclose(g_critical(d),1+2*d,abs_tol=1e-11)
    return d


def plot():
    import numpy as np
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({'pdf.fonttype':42,'font.size':9,'axes.spines.right':False,
                         'axes.spines.top':False,'axes.labelsize':10})
    fig, (ax,bx) = plt.subplots(1,2,figsize=(7.0,2.86),layout='constrained')
    navy,teal,red = '#24436C','#08786F','#AC452B'
    d = np.linspace(.003,.9,420)
    v = np.array([g_critical(x) for x in d])
    ax.fill_between(d, d, v, facecolor='#D6EFEB')
    ax.plot(d,v,c=teal,lw=2,label=r'$g_c(\delta)$')
    ax.plot(d,d,c='#64748B',lw=1)
    ax.plot(d,1+2*d,c=navy,ls='--',label=r'$1+2\delta$')
    ax.fill_between(d,1+2*d,v,where=1+2*d<v,facecolor='#78BDB5',interpolate=True)
    ax.scatter([noisy_critical()],[1+2*noisy_critical()],s=27,c=red,zorder=5)
    ax.annotate(r'$\delta_*\simeq0.4183$', xy=(.419,1.835),
                xytext=(.226,2.26),c=red,arrowprops=dict(arrowstyle='-',color=red))
    ax.text(.33,1.0,'Lower cost',color='#075F59',ha='center')
    ax.text(.54,.20,r'Excluded ($g\leq\delta$)',color='#5C6875',fontsize=8,ha='center')
    ax.set(xlim=(0,.9),ylim=(0,2.65),xlabel=r'$\delta$',ylabel=r'$g$')
    ax.legend(frameon=False,loc='upper center',bbox_to_anchor=(.5,-.19),ncol=2,fontsize=8)
    ax.set_title('(a)  Six-state construction',loc='left',fontweight='bold',fontsize=10)
    for g0,col,style,label in [(None,teal,'-',r'$g=1+2\delta$'),(1.5,navy,'--',r'$g=1.5$'),
                               (1.8,red,':',r'$g=1.8$')]:
        grid = np.linspace(.004, .48 if g0 is None else (g0-1)/2,420)
        sav = [max(0,best(z,g0 or (1+2*z))['relative_saving']*1e6) for z in grid]
        bx.plot(grid,sav,c=col,ls=style,lw=2,label=label)
    d0,gt=9/41,59/41
    actual = 1-404*log(10285/4831)/(405*log(17/8))
    bx.scatter([d0],[actual*1e6],s=23,c='#182E48',zorder=5,label='Rational example')
    bx.set(xlim=(0,.48),xlabel=r'$\delta$',ylabel=r'Best relative saving ($10^{-6}$)')
    bx.set_title('(b)  Noisy Poisson sensor',loc='left',fontweight='bold',fontsize=10)
    bx.set_ylim(bottom=-0.5)
    bx.legend(frameon=False,loc='upper center',bbox_to_anchor=(.5,-.19),ncol=2,fontsize=7.6)
    for a in (ax,bx):
        a.tick_params(direction='out',length=3,labelsize=8)
    for ext in ('pdf','png'):
        fig.savefig(BASE/('six_phase.'+ext),dpi=260,bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--plot', action='store_true')
    args = p.parse_args()
    results = {
        'poisson':audit(F(9,41),F(59,41),F(40,41),F(1,200),F(17,8),F(10285,4831),True),
        'other':audit(F(3,5),F(1),F(4,5),F(1,16),F(16),F(1672,97)),
        # Reproduce Park, doi:10.5281/zenodo.25221744, eqs. (2),(15)-(17),
        # at epsilon=1/10 after dividing every rate by 5/3.
        'park_endpoint':audit(F(3,5),F(33,50),F(4,5),F(1,4),F(84),F(14385,109)),
        'poisson_cutoff':noisy_critical()
    }
    (BASE/'six_checks.json').write_text(json.dumps(results, indent=2,default=str)+'\n',encoding='utf-8')
    for k in ('poisson','other','park_endpoint'):
        a = results[k]
        print(k, a['four'], a['six'], a['saving'], a['relative_saving'],a['best_in_family'])
    print('threshold',results['poisson_cutoff'])
    if args.plot:
        plot()
