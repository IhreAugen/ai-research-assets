"""Verify two independent witnesses with integer arithmetic. No NumPy or SciPy needed.

The compressed data are UTF-8 JSON arrays of fourth differences of quantized
nodal values. Decode only. The lower and upper fields need not solve any PDE.
"""
from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt
from pathlib import Path
import json
import lzma

HERE = Path(__file__).resolve().parent
M = 1024
MULT = 10**6
ROUND = 10**22


def meshes(m):
    # x has m intervals, denominator m^2. z contains normalized midpoints of x.
    assert m % 2 == 0
    x = [2*i*i if 2*i <= m else m*m-2*(m-i)**2 for i in range(m+1)]
    z = [(x[i]+x[i+1])//2-1 for i in range(m)]
    assert x[-1] == m*m and z[-1] == m*m-2 and x[0] == z[0] == 0
    return x, z


def encode_row(vals):
    for j in range(4):
        vals = [a-b for a, b in zip(vals, [0]+vals)]
    return vals


def field(grid, rows, is_stream):
    n, scale = len(grid)-1, grid[-1]*MULT
    f = [[0]*(n+1) for i in range(n+1)]
    assert len(rows) == n//2+1
    for i, vals in enumerate(rows):
        assert len(vals) == n-2*i+1 and all(type(x) is int for x in vals)
        for k in range(4):
            vals = list(accumulate(vals))
        for j, v in enumerate(vals, i):
            assert abs(v) <= 2*scale
            if i+j == n and is_stream:
                assert 2*v == scale
            f[i][j] = v
            f[n-j][n-i] = scale-v if is_stream else v
    if is_stream:
        assert all(f[i][i] == MULT*x for i, x in enumerate(grid))
    else:
        for i in range(n+1):
            for j in range(i):
                f[i][j] = f[j][i]
        assert all(v == 0 for v in f[0]+f[-1])
    return f


def up(num, den):
    return -((-num)//den)


def lower(x, f):
    d = [b-a for a, b in zip(x, x[1:])]
    scale = x[-1]*MULT
    diag = sum(w*(f[i][i]+f[i+1][i+1]) for i, w in enumerate(d))
    J = Q(diag, 2*scale*x[-1])
    # D is affine between mesh rows. Round each cell cost upwards.
    rows = [sum(up((a-b)**2*ROUND, w) for a, b, w in zip(row, row[1:], d))
            for row in f]
    D = Q(max(rows)*x[-1], scale**2*ROUND)
    assert D > 0 and J > 0
    return 2*J**2/D


def sqrt_up(x):
    s = isqrt(x.numerator*ROUND**2//x.denominator)
    return Q(s+1, ROUND)


def upper(z, psi):
    # g is affine in each open strip. We use the square root of its average.
    h = [b-a for a, b in zip(z, z[1:])]
    n, scale = len(h), z[-1]*MULT
    total = Q(0)
    profile = []
    for i, width in enumerate(h):
        v = lambda j: (psi[j][i+1]-psi[j][i])**2
        w = lambda j: (psi[i+1][j]-psi[i][j])**2
        a = sum(h[j]*v(j+1) for j in range(i))+sum(h[j]*w(j+1) for j in range(i,n))
        b = sum(h[j]*v(j) for j in range(i+1))+sum(h[j]*w(j) for j in range(i+1,n))
        # This is width^2 times the mean strip cost in physical coordinates.
        mass = sqrt_up(Q(a+b, 2*scale**2*z[-1]))
        total += mass
        profile.append(mass)
    return 2*total**2, [p/total for p in profile]


def read_data():
    with lzma.open(HERE/"fields.json.xz", "rt", encoding="utf-8") as src:
        saved = json.load(src)
    assert saved["intervals"] == M and saved["multiplier"] == MULT
    return saved


def witnesses():
    source = read_data()
    x, z = meshes(M)
    lo = lower(x, field(x, source["potential"], False))
    hi, profile = upper(z, field(z, source["stream"], True))
    return lo, hi, profile


def main():
    lo, hi, profile = witnesses()
    assert Q(3037589, 10**7) < lo <= hi < Q(3037606, 10**7)
    assert hi-lo < Q(15, 10**7)
    assert sum(profile) == 1 and min(profile) > 0
    rec = dict(intervals=M, lower=str(lo), upper=str(hi), gap=str(hi-lo),
               denominator=10**10, lower_rounded=lo*10**10//1,
               upper_rounded=-((-hi*10**10)//1))
    (HERE/"limit.json").write_text(json.dumps(rec, indent=2)+"\n", encoding="utf-8", newline="\n")
    print(rec)


if __name__ == "__main__":
    main()
