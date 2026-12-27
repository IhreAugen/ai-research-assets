"""Independent checks of the exact three-phase identity and its limit.

Only mpmath is required. Runs on one CPU thread and reads no data files.
The numerical integrations below check identities, not global optimality.
"""
from pathlib import Path
import json
import mpmath as mp

mp.mp.dps = 80
q = mp.mpf
HERE = Path(__file__).resolve().parent


def check(test, name):
    if not test:
        raise ValueError(name)


def cost(l, r):
    if l == r == 0:
        return q(0)
    check(l > 0 and r > 0, "nonreciprocal pair")
    return (l-r)*mp.log(l/r)


def F2(a,h):
    return 4*a*mp.atanh(a) + 2*a*mp.atanh(2*a/h)


def endpoint_weights(z, middle, mean):
    s,y,t = z
    right = (mean-s-middle*(y-s))/(t-s)
    return [1-middle-right,middle,right]


def trial(a,tau):
    """Maximizing negative branch for tau < 8/3."""
    h = 3+tau*a
    y = (-3*tau-mp.sqrt(9*tau**2+512))/32
    c = -(tau+8*y/3)/(8*(1-y*y))
    ep = c*a
    D = ep*(1-y*y)/(1-ep*(1+y*y))
    disc = mp.sqrt((D*y)**2+4*(1+D))
    s,t = (D*y-disc)/2,(D*y+disc)/2
    z = [s,y,t]
    mu = endpoint_weights(z,ep,q(0))
    # This variant omits a higher-order correction to the central
    # reverse exit rate. It still satisfies all constraints exactly.
    al = [m*(1+a*x+(1+1/h**2)*a*a*(x*x-1)) for m,x in zip(mu,z)]
    pred = q(4)/243*(1-y*y)*(-tau-8*y/3)**2
    return h,z,mu,al,pred


def outer(a,h,location,weight,entry_rate):
    x = location
    z0 = [q(-1), x, q(1)]
    p0 = endpoint_weights(z0,weight,q(0))
    al0 = endpoint_weights(z0,weight*entry_rate,a)
    z,p,al = (list(v) for v in zip(*sorted(zip(z0,p0,al0))))
    return h,z,p,al


def verify(a,h,z,mu,al,extend=False):
    check(min(mu)>0 and min(al)>=0, "mass")
    dot = lambda m,v: sum(l*r for l,r in zip(m,v))
    check(max(abs(sum(mu)-1),abs(sum(al)-1),abs(dot(mu,z)),
              abs(dot(al,z)-a))<q('1e-66'), "entry moments")
    t = [1-a*x for x in z]
    de = [m*r for m,r in zip(mu,t)]
    rev = [v/m for v,m in zip(al,mu)]
    R = lambda x: -h*x-a*(1+x*x)
    g1,g2 = z[1]-z[0],z[2]-z[1]
    # Solve independently from the two outer endpoint drifts.
    p1 = mu[0]*R(z[0])/g1
    n1 = p1-al[0]+de[0]
    n2 = -mu[2]*R(z[2])/g2
    p2 = n2-al[2]+de[2]
    check(min(p1,p2,n1,n2)>0, "nonpositive internal flux")
    check(abs(-n1*g1+p2*g2-mu[1]*R(z[1]))<q('1e-64'),"middle drift")
    F = sum(cost(u,v) for u,v in zip(al,de)) + cost(p1,n1)+cost(p2,n2)
    A0 = -2*mp.atanh(a)-2*a/(1-a*a)-mp.atanh(2*a/h)
    B0 = 2*a*a/(1-a*a)-mp.log(h*h-4*a*a)/2
    P0 = 4*a**3/(1-a*a)+2*a-h*A0
    def clip(x):
        return max(-1,min(1,x)) if extend else x

    def phi(x):
        return -2*a/(h+2*a*clip(x))

    def potentials(x):
        w = clip(x)
        p = phi(x)
        A = A0+p+p*p*(x-w)
        B = mp.log(h+2*a*w)+A0*w+B0+(x-w)*(A0-p)+p*p*(x-w)**2/2
        return A,B

    base = F2(a,h)
    local = surplus = energy = q(0)
    for i,x in enumerate(z):
        A,B = potentials(x)
        ell = mp.lambertw(mp.exp(1+B))
        local += mu[i]*(A*R(x)-t[i]*(ell+1/ell-2)-base-P0*x)
        exc = cost(rev[i],t[i])+B*(rev[i]-t[i])+t[i]*(ell+1/ell-2)
        check(exc>=-q("1e-68"), "local excess sign")
        surplus += mu[i]*exc
    for i,(p,n) in enumerate([(p1,n1),(p2,n2)]):
        l,r = z[i],z[i+1]
        current = p-n
        W = lambda x: p*(r-l)-current*(x-l)
        K = lambda x:(h+2*a*x)*current+2*a*W(x)
        check(abs(K(l)-K(r))<q("1e-68"),"gap constant")
        integrand = lambda x: W(x)*(current/W(x)-phi(x))**2
        grid = [l]+[q(x) for x in (-1,1) if extend and l<x<r]+[r]
        energy += mp.quad(integrand,grid)
    residual = abs(F-base-local-surplus-energy)
    check(residual<q("1e-60"), "dual identity")
    return F-base, residual, local, surplus, energy


def run():
    rows = []
    for tau in map(q,("-3","-1","0","1","2","2.5")):
        for a in map(q,("0.0005","0.000001","0.000000001")):
            h,z,p,al,pred = trial(a,tau)
            excess,err,local,surplus,energy = verify(a,h,z,p,al)
            actual = -excess/a**6
            if a<q("1e-8"):
                check(abs(actual-pred)<q("1e-7"), "crossover limit")
            rows.append(dict(a=float(a),tau=float(tau),location=float(z[1]),
                        predicted=float(pred),scaled_gain=float(actual),
                        scaled_local=float(local/a**6),scaled_excess=float(surplus/a**6),
                        scaled_integral=float(energy/a**6),identity_error=float(err)))
    tail = []
    a,h=q('0.05'),q(3)
    for x,r in [(-2,1),(-7,.5),(-35,.5),(8,1.5),(16,1.5),(20,0)]:
        h,z,p,al=outer(a,h,q(x),q('0.000001'),q(r))
        excess,err,*_ = verify(a,h,z,p,al,extend=True)
        check(excess>0,"remote example")
        tail.append(dict(location=x,phase_weight=1e-6,constant_extension=True,
                         cost_excess=float(excess),identity_error=float(err)))
    result={"near_threshold":rows,"exterior_phases":tail}
    (HERE/"crossover_checks.json").write_text(json.dumps(result,indent=2)+"\n",
                                              encoding="ascii")
    print("Dual identity passed",len(rows)+len(tail),"checks")
    print("Largest identity error",max(r["identity_error"] for r in rows+tail))
    print("Critical scaled gain",[r for r in rows if r["tau"]==0][-1])


if __name__=="__main__":
    run()
