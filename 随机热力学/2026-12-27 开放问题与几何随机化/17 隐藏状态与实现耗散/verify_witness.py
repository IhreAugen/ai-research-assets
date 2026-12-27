"""Independent exact certificates for q=1/20. Standard Python only.

witness.json stores, per number m of B phases, the integers for the m
increasing node coordinates, m-2 interior occupations, and m-2 interior
entry probabilities in that order, all divided by 'scale'. No floating
point arithmetic enters the claims or output.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
SCALE = 10**25


def insist(condition):
    if not condition:
        raise ValueError("certificate rejected")


def ends(z, interior, mean):
    last = (mean-z[0]-sum((x-z[0])*p for x,p in zip(z[1:-1],interior))) / (z[-1]-z[0])
    return [1-last-sum(interior), *interior, last]


def lo(x):
    return Q((SCALE*x).numerator // (SCALE*x).denominator, SCALE)


def hi(x):
    return -lo(-x)


def jeffreys(u, v):
    """Enclose (u-v) log(u/v), using a geometric tail after reduction."""
    if u < v:
        u,v = v,u
    insist(v>0)
    ratio, power = u/v,0
    while ratio >= 2:
        ratio /= 2
        power += 1

    def log_bounds(r):
        y = (r-1)/(r+1)   # 0 to 1/3
        q = y*y
        t, partial = y, Q(0)
        for j in range(28):
            partial += 2*t/(2*j+1)
            t *= q
        return lo(partial), hi(partial+2*t/(57*(1-q)))

    l2,u2 = log_bounds(Q(2))
    l,u0 = log_bounds(ratio)
    return lo((u-v)*(l+power*l2)),hi((u-v)*(u0+power*u2))


def interval(x,y,places=14):
    c = 10**places
    a,b = x*c,y*c
    l,r = a.numerator//a.denominator, -((-b.numerator)//b.denominator)
    return [f"{s//c}.{s%c:0{places}d}" for s in [l,r]]


def certify(m, numbers, scale):
    insist(len(numbers)==3*m-4)
    a = Q(19,21)
    vals = [Q(v,scale) for v in numbers]
    z = vals[:m]
    insist(all(x<y for x,y in zip(z,z[1:])))
    mu = ends(z, vals[m:2*m-2], 0)
    al = ends(z, vals[2*m-2:], a)
    t = [1-a*x for x in z]
    de = [u*v for u,v in zip(mu,t)]
    insist(min(mu+al+de)>0)
    insist(sum(mu)==sum(al)==sum(de)==1)
    insist(sum(u*x for u,x in zip(mu,z))==0)
    insist(sum(u*x for u,x in zip(al,z))==a)
    # Directed edge flux arrays with a zero on each outer boundary.
    f,b = [Q(0)],[Q(0)]
    for i in range(m-1):
        drift = -2*z[i]-a*(1+z[i]**2)
        prev = b[i]*(z[i]-z[i-1]) if i else Q(0)
        forward = (mu[i]*drift+prev)/(z[i+1]-z[i])
        reverse = forward-f[i]+b[i]-al[i]+de[i]
        insist(min(forward,reverse)>0)
        f.append(forward)
        b.append(reverse)
    f.append(Q(0))
    b.append(Q(0))
    for i in range(m):
        insist(al[i]+f[i]+b[i+1] == de[i]+f[i+1]+b[i])
        drift = -t[i]*z[i]
        if i>0:
            drift += b[i]*(z[i-1]-z[i])/mu[i]
        if i+1<m:
            drift += f[i+1]*(z[i+1]-z[i])/mu[i]
        insist(drift == -a-3*z[i])
    # Thus S1=-1+a z, Sz=-a-3z. This closed two-dimensional
    # subspace and the two entry moments prove the entire dwell law.
    bounds = [jeffreys(x,y) for x,y in zip(al+f[1:-1],de+b[1:-1])]
    lower,upper = [Q(7,20)*sum(col) for col in zip(*bounds)]
    insist(0 <= upper-lower < Q(1,10**20))
    return dict(total_states=m+1,entropy_rate=interval(lower,upper),
                certified_width_below="1e-20 before decimal display",
                all_rates_reciprocal=True,stationarity_and_full_law="exact")


if __name__=="__main__":
    data = json.loads((HERE/"witness.json").read_text("ascii"))
    insist(data["q"]=="1/20")
    results = [certify(int(m),entry,data["scale"]) for m,entry in data["witnesses"].items()]
    print(json.dumps(results,indent=2))
