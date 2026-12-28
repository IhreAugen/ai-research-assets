"""Exact delayed-feedback checks. Pure Python 3.10+ with rational arithmetic."""
import csv
import json
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
ZERO, ONE = F(0), F(1)


def csvwrite(stem, data):
    with (HERE/(stem+".csv")).open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(data[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(data)


def transpose(A):
    return list(map(list, zip(*A)))


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), ZERO)


def mul(A, B):
    Bt = transpose(B)
    return [[dot(row, col) for col in Bt] for row in A]


def add(A, B, factor=ONE):
    return [[a+factor*b for a, b in zip(x, y)] for x, y in zip(A, B)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def reduce(A, inv=False):
    n, m = len(A), len(A[0])
    R = [list(map(F, a)) + (b if inv else []) for a, b in zip(A, eye(n))]
    d, r = ONE, 0
    for j in range(m):
        i = next((i for i in range(r, n) if R[i][j]), None)
        if i is None:
            continue
        if i != r:
            R[r], R[i] = R[i], R[r]
            d = -d
        z = R[r][j]
        d *= z
        R[r] = [x/z for x in R[r]]
        for i in range(n):
            if i != r and R[i][j]:
                R[i] = [x-R[i][j]*y for x, y in zip(R[i], R[r])]
        r += 1
        if r == n:
            break
    return r, (d if m == n == r else ZERO), [row[m:] for row in R]


def inverse(A):
    r, d, B = reduce(A, True)
    assert d and r == len(A) and mul(A, B) == eye(len(A))
    return B


def det(A):
    return reduce(A)[1]


def rank(A):
    return reduce(A)[0]


def trace(A):
    return sum(r[i] for i, r in enumerate(A))


def value(S, K, H):
    return trace(mul(mul(inverse(S), K), mul(inverse(H), transpose(K))))/2


def cov(rate, masses, x):
    """Argument x=exp(-t). Positive integral relaxation rates in this audit."""
    return sum((w*x**j for j, w in zip(rate, masses)), ZERO)


def blocks(rate, masses, gaps, times, z, noise=ZERO, old=ZERO):
    c = lambda x: cov(rate, masses, x)
    S = [[c(min(s, t)/max(s, t))+old*(i == j)-c(s)*c(t)/(1+noise)
          for j, t in enumerate(gaps)] for i, s in enumerate(gaps)]
    K = [[c(z*s*u)-c(z*s*v)-c(s)*(c(z*u)-c(z*v))/(1+noise)
          for u, v in zip(times, times[1:])] for s in gaps]
    h = [[c(min(u, v)/max(u, v)) for v in times] for u in times]
    D = [[F(j == i)-F(j == i+1) for j in range(len(times))] for i in range(len(times)-1)]
    H = mul(mul(D, h), transpose(D))
    return S, K, H


def group_expansion(rate, masses, gaps, times, noise):
    """Return ascending powers for the square determinant in exp(-delay)."""
    k = len(gaps)
    assert len(times) == k+1
    c = lambda x: cov(rate, masses, x)
    coeff = [ZERO]*(sum(rate[-k:])+1)
    for I in combinations(range(len(rate)), k):
        X = [[(s**rate[j]-c(s)/(1+noise))*masses[j] for j in I] for s in gaps]
        Y = [[u**rate[j]-v**rate[j] for u, v in zip(times, times[1:])] for j in I]
        val = det(X)*det(Y)
        if I == tuple(range(k)) and (len(rate)>k or noise):
            assert val > 0
        coeff[sum(rate[j] for j in I)] += val
    return coeff


def poly(coeff, x):
    t = ZERO
    for c in reversed(coeff):
        t = t*x+c
    return t


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def primitive(p):
    if not p:
        return []
    den = lcm(*(c.denominator for c in p))
    q = [c.numerator*(den//c.denominator) for c in p]
    g = gcd(*q)
    return [F(c//g) for c in q]


def sturm(p):
    p = primitive(trim(p))
    seq = [p, [c*i for i, c in enumerate(p)][1:]]
    while seq[-1]:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            k, ratio = len(a)-len(b), a[-1]/b[-1]
            for i, c in enumerate(b):
                a[k+i] -= ratio*c
            a = trim(a)
        seq.append(primitive([-x for x in a]))
    return [s for s in seq if s]


def count_roots(coeff):
    # Remove endpoint factors before Sturm counting in (0,1).
    p = trim(coeff)
    while p and p[0] == 0:
        p = p[1:]
    assert p
    while sum(p) == 0:
        q = [p[-1]]
        for c in p[-2:0:-1]:
            q.append(c+q[-1])
        p = q[::-1]
    seq = sturm(p)

    def signs(x):
        v = [poly(q, x) for q in seq]
        s = [y > 0 for y in v if y]
        return sum(a != b for a, b in zip(s, s[1:]))
    return signs(ZERO)-signs(ONE)


def bracket(p, bits=62):
    assert poly(p, ONE)<0
    lo, hi = ZERO, ONE
    for _ in range(bits):
        mid = (lo+hi)/2
        v = poly(p, mid)
        if v < 0:
            hi = mid
        elif v > 0:
            lo = mid
        else:
            return mid, mid
    return lo, hi


def two_mode():
    rate, w, gaps, z = [1, 2], [F(1, 2)]*2, [F(1, 2)], F(2, 3)
    phases = [[ONE, F(1, 2)], [ONE, F(3, 4), F(1, 2)]]
    rows = []
    for noise in [ZERO, F(1, 46), F(1, 14), F(1, 8)]:
        for old in [ZERO, F(1, 3)]:
            for b in phases:
                S, K, H = blocks(rate, w, gaps, b, z, noise, old)
                W = value(S, K, H)
                if len(b) == 2 and not noise:
                    assert W == 0
                if len(b) == 3 and not noise:
                    assert K == [[-F(1, 576), F(1, 576)]] and W > 0
                # Full measurement record, without first residualizing the past.
                c = lambda x: cov(rate, w, x)
                O = [[1+noise, c(gaps[0])], [c(gaps[0]), 1+old]]
                R = [[c(z*s*u)-c(z*s*v) for u, v in zip(b, b[1:])] for s in [ONE]+gaps]
                recent = value([[1+noise]], [R[0]], H)
                full = value(O, R, H)
                assert W == full-recent
                rows.append(dict(controls=len(b)-1, recent_noise=noise, old_noise=old,
                                 k1=K[0][0], k2=K[0][-1] if len(b) == 3 else "",
                                 residual_variance=S[0][0], recent=recent, total=full, gain=W))
    csvwrite("two_mode", rows)
    return rows[1]["gain"]


def square_cases():
    rows, coeffs = [], []
    for k in range(1, 7):
        for irregular in [False, True]:
            for extra in [1, 2, 3]:
                m = k+extra
                rate = list(range(1, m+1)) if not irregular else [j+1+j//3 for j in range(m)]
                w = [F(1, m)]*m if not irregular else [F(2*(j+1), m*(m+1)) for j in range(m)]
                gaps = [F(1, 2**i) for i in range(1, k+1)] if not irregular else [F(3, 3+i) for i in range(1, k+1)]
                times = [F(1, 2**i) for i in range(k+1)] if not irregular else [F(k+2-i, k+2) for i in range(k+1)]
                base = group_expansion(rate, w, gaps, times, ZERO)
                mid = group_expansion(rate, w, gaps, times, ONE)
                raw = [2*x-y for x, y in zip(mid, base)]
                threshold = abs(sum(base))/sum(raw)
                assert sum(raw)>0 and (-1)**k*sum(base)>0
                assert count_roots(raw)==0
                for tag, noise in [("clean",ZERO), ("half",threshold/2),
                                   ("level",threshold), ("twice",2*threshold)]:
                    p = [(x+noise*y)/(1+noise) for x, y in zip(base, raw)]
                    roots = count_roots(p)
                    edge = int(not sum(p))
                    assert roots == int(k % 2 == 1 and noise < threshold)
                    assert edge == int(k % 2 == 1 and noise == threshold)
                    lo, hi = bracket(p) if roots else ((ONE, ONE) if edge else ("",""))
                    for z in (ONE, F(2, 3), F(3, 10)):
                        S, K, H = blocks(rate, w, gaps, times, z, noise)
                        assert poly(p, z) == det(K)
                        assert det(S)>0 and det(H)>0 and rank(K) >= k-1
                    rows.append(dict(k=k, n_modes=m, irregular=int(irregular), noise_level=tag,
                                     noise=noise, threshold_magnitude=threshold, interior_roots=roots,
                                     at_zero_delay=edge, exp_delay_low=lo, exp_delay_high=hi))
                coeffs.append(dict(k=k, n_modes=m, irregular=irregular, rate=rate,
                                   weights=w, past=gaps, control=times, clean=base, raw=raw))
    csvwrite("exact_roots", rows)
    (HERE/"polynomials.json").write_text(json.dumps(coeffs, indent=2, default=str)+"\n",
                                          encoding="utf-8", newline="\n")
    return dict(square_families=len(coeffs), sturm_cases=len(rows), interior=sum(x["interior_roots"] for x in rows),
                boundary=sum(x["at_zero_delay"] for x in rows))


def rectangular():
    count, direct = 0, 0
    for m in range(1, 7):
        r = list(range(1, m+1))
        w = [F(1, m)]*m
        for k in range(1, 6):
            past = [F(1, 1+i) for i in range(1, k+1)]
            for n in range(1, 6):
                times = [F(3, 3+j) for j in range(n+1)]
                for noise in (ZERO, F(1, 6)):
                    for z in (ONE, F(1, 3), F(2, 3)):
                        S, K, H = blocks(r, w, past, times, z, noise, F(1, 4))
                        capacity = m if noise else m-1
                        expected = min(k, n, capacity)
                        possible_loss = n == min(k, capacity) and n % 2 and m > n
                        if not possible_loss:
                            assert rank(K)==expected
                        else:
                            assert rank(K) in {expected,expected-1}
                        assert det(H)>0 and det(S)>0
                        count += 1
                        if k<=3 and n<=3:
                            C = lambda x: cov(r,w,x)
                            g = [ONE]+past
                            J = [[C(min(u,v)/max(u,v))+(noise if i==0 else F(1,4))*(i==j)
                                  for j,v in enumerate(g)] for i,u in enumerate(g)]
                            M = [[C(z*s*u)-C(z*s*v) for u,v in zip(times, times[1:])] for s in g]
                            assert value(S,K,H)==value(J,M,H)-value([[1+noise]],[M[0]],H)
                            direct += 1
    for k in range(1, 6):
        past = [F(1, i+1) for i in range(1, k+1)]
        for n, t in [(1, [ONE, F(1,2)]), (2, [ONE,F(3,4),F(1,2)])]:
            for nu in [ZERO,F(1,100)]:
                _, K, _ = blocks([1,2], [F(1,3),F(2,3)], past, t, F(2,3), nu)
                assert rank(K) == (min(k,n) if nu else n-1)
    return dict(rank_cases=count, saturated_tests=20, gain_comparisons=direct)


def run():
    gain = two_mode()
    report = dict(square_cases(), **rectangular(), recovered_gain=str(gain), arithmetic="fractions.Fraction")
    (HERE/"rational.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8", newline="\n")
    print(report, flush=True)


if __name__ == "__main__":
    run()
