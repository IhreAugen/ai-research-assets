"""Check the analytic boundary and the nested threshold at high precision.

Requires mpmath and the independent quadrature in check_crossover.py.
The trial enforces equality of the full-law span, not a finite selection
of transform values. Numbers below test the implementation of the proof.
"""
from pathlib import Path
import json
import mpmath as mp
from check_crossover import check, endpoint_weights, verify

mp.mp.dps = 180
q = mp.mpf
HERE = Path(__file__).resolve().parent


def A0(a,h):
    return -2*mp.atanh(a)-2*a/(1-a*a)-mp.atanh(2*a/h)


def Qstar(a,h):
    """Endpoint value D_ww/(8 a^2) at w = -a."""
    d = h-2*a
    b = 2/d + A0(a,h)/a
    return (-8*a/d**2-2*(1-a)*b/(1+a)-(1-a)**2*b**2/2)/(8*a*a)


def reverse(a,h,z):
    B0 = 2*a*a/(1-a*a)-mp.log(h*h-4*a*a)/2
    B = mp.log(h+2*a*z) + A0(a,h)*z + B0
    return (1-a*z)/mp.lambertw(mp.exp(1+B))


def analytic_trial(a,h,distance):
    eps = a/3
    y = -1+distance/8
    C = 1+1/h**2

    def pair(x):
        # These are U(1+a*z*L) and U[L-C(1+a*z*L)]/a.
        UL = (reverse(a,h,x)-1-a*x)/a**2
        T = x*x-1 + a*x*UL
        return T,(UL-C*T)/a

    def test(left,right):
        z = [left,y,right]
        p = endpoint_weights(z,eps,q(0))
        M = list(map(pair,z))
        return tuple(sum(u*m[k] for u,m in zip(p,M)) for k in (0,1))

    left,right = mp.findroot(test,(-1-eps*distance/4,1+eps*distance**2/64),
                             tol=q("1e-157"),maxsteps=15)
    z = [left,y,right]
    check(left<y<right and max(map(abs,test(left,right)))<q("1e-132"),
          "regularized constraints")
    p = endpoint_weights(z,eps,q(0))
    al = [m*reverse(a,h,x) for m,x in zip(p,z)]
    return z,p,al


def run():
    rows = []
    expected = q(4)/2187
    for a in map(q,("0.001","0.00001","0.0000001")):
        ray = 3+8*a/3
        threshold = mp.findroot(lambda h: Qstar(a,h),ray+7*a*a/45)
        shift = (threshold-ray)/a**2
        check(abs(Qstar(a,threshold))<q("1e-154"),"endpoint equation")
        check(abs(shift-q(7)/45)<a,"boundary coefficient")
        for label,h in [("tangent",ray),("below",ray-a*a),
                        ("fine",threshold-a**4)]:
            distance = (threshold-h)/a
            check(abs(-q(243)/64*Qstar(a,h)/a/distance-1)<8*a,
                  "distance and endpoint derivative")
            check(distance>0,"side of crossover")
            z,p,al = analytic_trial(a,h,distance)
            diff,err,local,surplus,energy = verify(a,h,z,p,al)
            scale = a**6*distance**3
            value = -diff/scale
            check(abs(value/expected-1)<20*a, "nested limit")
            check(err<q("1e-34")*scale,"identity residual")
            if label=="tangent":
                target = expected*(q(7)/45)**3
                check(abs(-diff/a**9/target-1)<24*a, "ninth-order law")
            rows.append(dict(branch=label,drive=float(a),shift=float(shift),
                            distance=float(distance),relative_identity_error=float(err/scale),
                            scaled_gain=float(value),target=float(expected),
                            local_over_scale=float(local/scale),
                            integral_over_scale=float(energy/scale),
                            excess_over_scale=float(surplus/scale),
                            scaled_ninth_order_gain=float(-diff/a**9)))
    data = {"precision":mp.mp.dps,"tests":rows}
    (HERE/"tangent_checks.json").write_text(json.dumps(data,indent=2)+"\n",
                                            encoding="ascii")
    print("Nested threshold passed",len(rows),"checks")
    print("Largest dual residual over a^6 distance^3",
          max(row["relative_identity_error"] for row in rows))
    print("Smallest drive",rows[-3:])


if __name__=="__main__":
    run()
