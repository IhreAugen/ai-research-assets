"""Construct a single linear estimate from the matched moments, at arbitrary precision."""
import mpmath as mp
from spectra import save
from matched import array


def reconstruct(k, digits):
    # The first k+1 cumulants give ordinary moments nu_0,...,nu_k.
    with mp.workdps(digits):
        theta = mp.pi/(6*k)
        weights = []
        rate = []
        for side in (0, 1):
            sites = []
            for j in range(side, 6*k, 2):
                if j % 3 == 0 and j != 0:
                    continue
                x = mp.sin(j*theta)
                g = mp.mpf(2)/3 if j == 0 else 1/(8*k**2*x**2)
                sites.append((g, 1-x*x))
            weights.append(sites)
            rate.append(mp.fsum(g*2/(1+mp.sqrt(1-p)) for g, p in sites))
        raw = [[mp.fsum(g*p**i for g, p in sites) for i in range(k+1)] for sites in weights]
        # -[y^i]P(1-y)=nu_(i-1)/i. The one-site expansion has binomial coefficients.
        nu = [[u*mp.binomial(2*i, i)/4**i for i, u in enumerate(mom)] for mom in raw]
        scale = mp.mpf(1)
        a = mp.log(2)
        last = mp.mpf(2)
        m = k//2
        left, right = [1], [-1, 2]
        coeff = [mp.mpf(2)]+[mp.mpf(0)]*k
        for n in range(1, 2*m):
            # Fourier coefficient of -log(1-p)/p at p=(1+cos t)/2.
            last = 4*a-last
            a = 1/mp.mpf(n)-a
            taper = min(1, mp.mpf(2*m-n)/m)
            for i, val in enumerate(right):
                coeff[i] += 2*last*taper*val
            scale = max(scale, max(map(abs, coeff)))
            future = [0]*(len(right)+1)
            for i, val in enumerate(right):
                future[i] -= 2*val
                future[i+1] += 4*val
            for i, val in enumerate(left):
                future[i] -= val
            left, right = right, future
        pred = [mp.fdot(coeff, measure) for measure in nu]
        assert abs(pred[0]-pred[1]) < mp.mpf("1e-24")
        return [float(x) for x in [*rate, pred[0], mp.log10(scale), mp.log10(mp.fsum(map(abs, coeff)))]]


if __name__ == "__main__":
    rows = []
    for k in [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]:
        digits = k+55
        a = reconstruct(k, digits)
        b = reconstruct(k, digits+35)
        assert a == b
        even, odd, est, scale, norm = a
        _, check = array(k)
        assert abs(even-check["rate_even"])+abs(odd-check["rate_odd"]) < 1.e-11
        rows.append(dict(k=k, order=k+1, estimate=est, rate_even=even, rate_odd=odd,
                         scaled_worst=k*max(abs(even-est), abs(odd-est)),
                         scaled_half_gap=k*(even-odd)/2, decimals=digits,
                         log10_peak_coefficient=scale, log10_l1=norm))
    save("reconstruction", rows)
    print("precision repeats and matched predictions passed for", len(rows), "orders")
