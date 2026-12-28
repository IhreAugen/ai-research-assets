"""Rational certificate separating the two 3D limits. Standard library only.

All arithmetic in the enclosures is integer or Fraction. The two analytic
remainders and the exterior maximum principle are proved in noise_proofs.tex.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt
from pathlib import Path
from certify import solve, write
import json

T, J, N, M, PARTS = 128, 10, 22, 8, 5
S, GRID = 10**64, 10**11
TRIPLES = list(combinations_with_replacement(range(M+2), 3))


def ceil(p, q):
    return -((-p)//q)


def sums(p, q, b):
    """Enclose exp(2t) (b=-1), I_0(2t) or I_1(2t), t=p/q."""
    l = S if b < 1 else S*p//q
    u = S if b < 1 else ceil(S*p, q)
    a, z = l, u
    for j in range(1, 601):
        x, y = (2*p, q*j) if b < 0 else (p*p, q*q*j*(j+b))
        l, u = l*x//y, ceil(u*x, y)
        a, z = a+l, z+u
    # For t<=128 both tail ratios are below 1/2 from now on.
    return a, z+u


def kernel(t):
    if t == 0:
        return [(S, S)]+[(0, 0)]*(M+1)
    p, q = t.numerator, t.denominator
    e, f = sums(p, q, -1)
    arr = []
    for i in (0, 1):
        a, b = sums(p, q, i)
        arr.append((S*a//f, ceil(S*b, e)))
    for j in range(1, M+2):
        a, b = arr[-2]
        x, y = arr[-1]
        arr.append((a-ceil(y*j*q, p), b-x*j*q//p))
    return [(max(0, a+x), min(S, b+y)) for (a, b), (x, y) in zip(arr, arr[1:])]


def short_times():
    # Closed interpolation quadrature, with weights found from exact monomials.
    nodes = [Q(i, N-1) for i in range(N)]
    w = solve([[x**j for x in nodes] for j in range(N)], [Q(1, j+1) for j in range(N)])
    D = 1
    for x in w:
        D *= x.denominator//gcd(D, x.denominator)
    weights = [int(x*D) for x in w]
    a = {key: 0 for key in TRIPLES}
    b = a.copy()
    assert T == 128
    for start, step in [(0, 1)]+[(2**i, 2**i) for i in range(7)]:
        for r in range(PARTS):
            for x, weight in zip(nodes, weights):
                h = kernel(start+(r+x)*step/PARTS)
                assert all(0 <= l <= u <= S for l, u in h)
                for key in TRIPLES:
                    i, j, k = key
                    left = h[i][0]*h[j][0]*h[k][0]*step*weight
                    right = h[i][1]*h[j][1]*h[k][1]*step*weight
                    a[key] += min(left, right)
                    b[key] += max(left, right)
    rem = 8*(Q(12, PARTS)**N/factorial(N)+(T-1)*Q(1, PARTS)**N)
    div = D*PARTS*S**3
    return {x: (Q(a[x], div)-rem, Q(b[x], div)+rem) for x in TRIPLES}


def poly(a, b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def tail_factor():
    # Machin's identity, alternating atan series and outward square roots.
    def atan(q):
        x = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(18))
        return x, x+Q(1, 37*q**37)
    a, b = atan(5)
    c, d = atan(239)
    p, q = 16*a-4*d, 16*b-4*c
    assert 3 < p < q < Q(22, 7)
    return Q(isqrt(S*S//(T*q**3)), S), Q(1+isqrt(S*S//(T*p**3)), S)


def long_times():
    A = [[1], [1, -2]]
    for i in range(1, M+2):
        B = poly(A[-1], [2, -4])
        for j, x in enumerate(A[-2]):
            B[j] -= x
        A.append(B)
    B = [Q(comb(2*i, i), 4**i) for i in range(J)]
    P = [poly([x+y for x, y in zip(a+[0], b)], B) for a, b in zip(A, A[1:])]
    assert max(map(len, P)) < 2*T
    L = max(sum(map(abs, x)) for x in P)
    def gamma(i):
        return Q(factorial(2*i), 2*16**i*factorial(i))
    B = [[x*gamma(i)/T**i for i, x in enumerate(a)] for a in P]
    # t^J exp(-t) decreases past T and exp(1)>8/3.
    err = 4*gamma(J)+(2+L)*T**J*Q(3, 8)**T
    assert err < T**J
    rem = 7*err/((J-1)*T**(J-1))
    s, t = tail_factor()
    out = {}
    for key in TRIPLES:
        i, j, k = key
        coeff = poly(poly(B[i], B[j]), B[k])
        v = sum(2*x/(2*r+1) for r, x in enumerate(coeff))
        assert v > 0
        out[key] = (s*v-rem, t*v+rem)
    return out


def potential():
    short, tail = short_times(), long_times()
    exact, report = {}, []
    for key in TRIPLES:
        a, b = short[key]
        x, y = tail[key]
        l, u = int((a+x)*GRID//1), int(-(-(b+y)*GRID//1))
        assert 0 < l <= u and u-l <= 3
        exact[key] = l, u
        report.append(dict(i=key[0], j=key[1], k=key[2], lower=l, upper=u, denominator=GRID))
    write("potential.csv", report)
    return lambda x: exact[tuple(sorted(x))]


def certificate(P):
    # The single contact and the star differ by a unit flow (1/3 per corner edge).
    a, b = P((1, 0, 0))
    c, d = P((0, 0, 0))
    assert c-b <= Q(GRID, 3) <= d-a
    lo, hi = Q(2*a, GRID), Q(2*b, GRID)
    assert 0 < lo <= hi
    outside = E = fourth = sums_w = 0
    for x in product(range(M+1), repeat=3):
        neighbours = [[v+(i == j)*d for i, v in enumerate(x)] for j in range(3)
                      for d in (-1, 1) if x[j]+d >= 0]
        l, u = P(x)
        left = len(neighbours)*l-sum(P(y)[1] for y in neighbours)
        right = len(neighbours)*u-sum(P(y)[0] for y in neighbours)
        assert left <= GRID*(sum(x) == 0) <= right
        if x == (0, 0, 0):
            continue
        for j in range(3):
            y = list(x)
            y[j] += 1
            l, u = P(x)
            v, w = P(y)
            low, up = max(0, l-w, v-u), max(u-v, w-l)
            if max(x) == M:
                outside = max(outside, up)
                continue
            # In the positive orthant h=1/2+P/R. Bound W by product of one-sided limits.
            g = Q(up, GRID)/lo
            assert g < 1
            W = (Q(1, 2)+Q(min(u, w), GRID)/lo)*(Q(1, 2)-Q(max(l, v), GRID)/hi)
            assert W >= 0
            E += 2*low**2
            fourth += 2*up**4
            term = 2*up**3*W/(1-g)
            sums_w += ceil(term.numerator, term.denominator)
    A = Q(2*fourth, 3*GRID**4)/lo**3
    B = Q(2*sums_w, GRID**3)/lo**2
    delta = Q(outside, GRID)
    R_tail = hi-Q(E, GRID**2)
    assert R_tail > 0
    C = R_tail*(delta/2+delta**2/(6*lo))/lo**2
    lower = Q(4, 81)/(hi+Q(2, 3))**3
    upper = A+B+C
    assert lower > Q(16, 1000) and upper < Q(15, 1000)
    def digit(x, sign):
        return sign*int((sign*x*GRID)//1)
    return dict(denominator=GRID, width=M, star_R_min=digit(lo, 1), star_R_max=digit(hi, -1),
                tail_gradient_max=digit(delta, -1), tail_energy_max=digit(R_tail, -1),
                inner_fourth_max=digit(A, -1), inner_pair_max=digit(B, -1),
                exterior_max=digit(C, -1), star_excess_max=digit(upper, -1),
                single_excess_min=digit(lower, 1))


def main():
    bounds = certificate(potential())
    print(bounds)
    (Path(__file__).parent/"separation.json").write_text(
        json.dumps(bounds, indent=2)+"\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
