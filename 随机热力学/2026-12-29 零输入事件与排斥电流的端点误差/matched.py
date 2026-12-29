"""Two positive parallel arrays that match a prescribed number of cumulants."""
from fractions import Fraction
from math import pi, sin, cos, fsum
from spectra import save


def array(k):
    rows = []
    weights, nodes, costs = [[], []], [[], []], [[], []]
    for j in range(6*k):
        if j % 3 == 0 and j != 0:
            continue
        t = j*pi/(3*k)
        w = 2/3 if j == 0 else 1/(8*k**2*sin(t/2)**2)
        p = cos(t/2)**2
        cost = 2/(1+abs(sin(t/2)))
        a, b = 2*w/(1+abs(sin(t/2))), 2*w*(1+abs(sin(t/2)))/p
        assert abs(a*b/(a+b)-w) < 3.e-13 and abs(4*a*b/(a+b)**2-p) < 4.e-13
        parity = j % 2
        weights[parity].append(w)
        nodes[parity].append(p)
        costs[parity].append(cost)
        rows.append(dict(k=k, parity=parity, node=j, p=p, share=w, source_rate=a,
                         drain_rate=b, cost=cost))
    assert abs(fsum(weights[0])-1) < 1.e-12 and abs(fsum(weights[1])-1) < 1.e-12
    moments = lambda j, r: fsum(w*p**r for w, p in zip(weights[j], nodes[j]))
    err = max(abs(moments(0, r)-moments(1, r)) for r in range(k+1))
    assert err < 2.e-12
    values = [fsum(w*x for w, x in zip(u, v)) for u, v in zip(weights, costs)]
    gap = values[0]-values[1]
    assert 1/(50*k) <= gap <= 8/(pi*(k-1))
    return rows, dict(k=k, matched_through=k+1, moment_check=err,
                      epsilon=float(Fraction(1, 6)+Fraction(1, 8*k)),
                      rate_even=values[0], rate_odd=values[1], gap=gap, scaled_gap=k*gap)


if __name__ == "__main__":
    nodes, summary, dilution = [], [], []
    for k in [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]:
        r, info = array(k)
        nodes.extend(r)
        summary.append(info)
        for L in [4**j for j in range(1, 13)]:
            # Add the same L-bond unit-conductance chain to each array, then scale the rates.
            delta = L**(-.5)
            eps = (1-delta)/(3*L) + delta*info["epsilon"]
            gap = delta*info["gap"]
            dilution.append(dict(k=k, L=L, share=delta, epsilon=eps, gap=gap,
                                 gap_over_noise=gap/eps, limit=info["gap"]/info["epsilon"]))
    save("matched", summary)
    save("contacts", nodes)
    save("dilution", dilution)
    print(len(summary), "arrays, maximum moment mismatch",
          max(r["moment_check"] for r in summary))
