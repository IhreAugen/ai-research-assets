"""Matched mean and variance, unequal third cumulants. Exact and numerical checks."""
from sectors import Q, edges_of_path, evaluate, save
from exact import full
import math
import numpy as np
import scipy.linalg as la


def tilted(n, edges):
    # Columns are sectors of the *physical* process. Only injection is counted.
    size = 1 << n
    A = np.zeros((size, size))
    B = np.zeros_like(A)
    for k in range(size):
        for i, j, rate in edges:
            if j < n:
                if (k >> i ^ k >> j) & 1:
                    dest = k ^ (1 << i) ^ (1 << j)
                else:
                    continue
            else:
                if ((k >> i) & 1) == (j == n):
                    continue
                dest = k ^ (1 << i)
            A[k, k] -= rate
            (B if j == n else A)[dest, k] += rate
    assert np.max(np.abs((A+B).sum(axis=0))) < 2.e-14
    return A, B


def top(A, B, z):
    lam = la.eigvals(A+z*B, check_finite=False)
    t = lam[np.argmax(lam.real)]
    assert abs(t.imag) < 2e-8
    return float(t.real)


def limit(z):
    if z >= 1:
        return math.asinh(math.sqrt(z-1))**2
    return -math.acos(math.sqrt(z))**2


def matched():
    from sympy import eye, symbols, cancel
    x, zsym = symbols("x z")
    inverses = []
    items = []
    scan = []
    models = []
    for label, r, target in [
            ("A", [1, 5, 4], Q(529, 2500)),
            ("B", [2, 2, 6], Q(49, 250))]:
        edges = edges_of_path(list(map(Q, r)))
        g = evaluate(2, edges)
        c = full(2, edges)
        assert g["G"] == c[0] == Q(1, 10)
        assert g["F"] == c[1]/c[0] == Q(1, 2)
        assert g["third"] == c[2]/c[0] == target
        items.append(dict(label=label, series_r=" ".join(map(str, r)), G=c[0],
                          **{f"c{k}": x/c[0] for k, x in enumerate(c, 1)}))
        models.append(tilted(2, edges))
        # Rebuild the two small determinant polynomials using exact edge rates.
        M = eye(4)*x/10
        for state in range(4):
            for i, j, rate in edges:
                if j < 2:
                    if state not in (1, 2):
                        continue
                    dest = 3-state
                else:
                    if ((state >> i) & 1) == (j == 2):
                        continue
                    dest = state ^ (1 << i)
                M[state, state] += rate
                M[dest, state] -= (zsym if j == 2 else 1)*rate
        pol = M.det().expand()
        assert pol.diff(zsym, 2) == 0
        inverses.append(cancel(-pol.subs(zsym, 0)/pol.diff(zsym)))
    a_inv = (x+10)*(2*x+5)*(2*x*x+33*x+50)/(100*(4*x+25))
    b_inv = (x+5)*(3*x+5)*(3*x*x+50*x+100)/(250*(3*x+10))
    gap = x**3*(12*x*x+190*x+325)/(500*(3*x+10)*(4*x+25))
    assert cancel(inverses[0]-a_inv) == cancel(inverses[1]-b_inv) == 0
    assert cancel(b_inv-a_inv-gap) == 0
    for i in range(-96, 97):
        field = i/32
        z = math.exp(field)
        a, b = [10*top(*pair, z) for pair in models]
        u = limit(z)
        assert min(a, b) >= u-1e-13
        scan.append(dict(field=field, z=z, A=a, B=b, diff=a-b, target=u))
    save("matched.csv", items)
    save("scan.csv", scan)


def chain(n):
    """Full-bias family with one defect in the middle. Relative to the bulk rate."""
    for p in ("unit", "square_root", "macroscopic"):
        r = [1.]*(n+1)
        if p == "square_root":
            r[n//2] = math.sqrt(n)
        elif p == "macroscopic":
            r[n//2] = n
        result = evaluate(n, edges_of_path(r), False)
        if p == "unit":
            assert abs(result["F"] - (n+2)/(3*(n+1))) < 1e-12
            assert abs(result["third"] - (n+2)*(n+3)/(15*(n+1)**2)) < 3e-12
        if n == 6:
            expected = full(n, edges_of_path(list(map(Q, r))), kmax=3)
            assert abs(result["third"] - float(expected[2]/expected[0])) < 1e-12
        yield dict(n=n, family=p, **result)


def data():
    res = [row for n in [4, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 64, 80, 96]
           for row in chain(n)]
    save("channels.csv", res)
    print("largest relative residual", max(r["residual"] for r in res))


if __name__ == "__main__":
    matched()
    data()
