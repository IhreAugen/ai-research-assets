"""Sector minima, exact symmetry reductions and independent counting-field checks. Single thread."""
from pathlib import Path
import csv
import json
import math
import numpy as np
from scipy.linalg import eigvalsh, eigh
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
ANGLE = math.pi/2


def save(name, rows):
    with (HERE/(name+".csv")).open("w", newline="", encoding="utf8") as f:
        out = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        out.writeheader()
        for row in rows:
            out.writerow({k: format(v, ".13g") if isinstance(v, (float, np.floating)) else v
                          for k, v in row.items()})


def lowest(H):
    n = H.shape[0]
    if n < 90:
        ev, v = eigh(H.toarray(), subset_by_index=[0, 0])
    else:
        ev, v = eigsh(H, k=1, which="SA", v0=np.ones(n)/np.sqrt(n), tol=2.e-13)
    f = v[:, 0]
    res = np.linalg.norm(H @ f-ev[0]*f)
    assert res < 4.e-11
    return ev[0], res


def layers(L, w, k):
    """Orthonormal basis of uniform states at specified layer counts, total k."""
    def compositions(rem, number, prefix):
        if number == 1:
            assert 0 <= rem <= w
            yield tuple(prefix+[rem])
            return
        for j in range(max(0, rem-w*(number-1)), min(w, rem)+1):
            yield from compositions(rem-j, number-1, prefix+[j])
    index = {a: t for t, a in enumerate(compositions(k, L-1, []))}
    n = len(index)
    row, col, data = [], [], []
    for a, t in index.items():
        diag = (w-a[0]+a[-1])/w
        for u, (p, r) in enumerate(zip(a, a[1:])):
            diag += (p*(w-r)+r*(w-p))/w**2
            if p > 0 and r < w:
                b = list(a)
                b[u] -= 1
                b[u+1] += 1
                other = index[tuple(b)]
                x = -math.sqrt(p*(w-r)*(w-p+1)*(r+1))/w**2
                row.extend([t, other])
                col.extend([other, t])
                data.extend([x, x])
        row.append(t)
        col.append(t)
        data.append(diag)
    H = coo_matrix((data, (row, col)), shape=(n, n)).tocsr()
    energy, res = lowest(H)
    return n, energy, res


def scan():
    rows, detail = [], []
    cases = [(L, 1) for L in range(2, 19)] + [(L, 2) for L in range(3, 12)]
    cases += [(L, 4) for L in range(3, 9)] + [(L, 8) for L in range(3, 7)]
    cases += [(3, w) for w in [16, 32, 64, 128, 256, 512]]
    cases += [(4, w) for w in [12, 16, 24, 32, 48]] + [(5, w) for w in [12, 16]]
    for L, w in cases:
        n = w*(L-1)
        spectrum = []
        for k in range(n//2+1):
            dim, value, res = layers(L, w, k)
            spectrum.append(value)
            detail.append(dict(L=L, w=w, k=k, dimension=dim, energy=value, residual=res))
        k = int(np.argmin(spectrum))
        decay = L*spectrum[k]
        BoverG = (L-1)*(L-2)/(6*L**2*(L*w-1))
        eps = 2/(3*L**2)+2*BoverG
        D = ANGLE**2-decay
        discrete = ANGLE**2-(L*math.sin(ANGLE/L))**2
        assert D > ANGLE**4*eps/7 and D-discrete >= ANGLE**4*BoverG/20-2.e-11
        rows.append(dict(L=L, w=w, bulk=n, k_low=k, G=1/L, B_over_G=BoverG, epsilon=eps,
                         decay=decay, defect=D, defect_over_noise=D/eps,
                         drop_term=discrete, remainder=D-discrete,
                         remainder_over_pair=(D-discrete)/BoverG if BoverG else ""))
    save("layers", rows)
    save("sector_minima", detail)
    print("layer graphs", len(rows), "blocks", len(detail), "largest block",
          max(r["dimension"] for r in detail), "max residual", max(r["residual"] for r in detail))


def incidence(n, edges, theta, h):
    rows = np.zeros((len(edges), n))
    rates, q = [], []
    for idx, (i, j, c) in enumerate(edges):
        if i < n:
            rows[idx, i] = 1.
        if j < n:
            rows[idx, j] = -1.
        rates.append(c)
        q.append(theta*(h[i]-h[j]))
    q, rates = np.array(q), np.array(rates)
    force = rows.T@(rates*np.sin(q)*np.cos(q))
    R = force@np.linalg.solve(rows.T@(rates[:, None]*rows), force)
    return float(R), float(rates@(q*q-np.sin(q)**2))


def physical(n, edges, theta):
    N = 2**n
    H = np.zeros((N, N))
    for k in range(N):
        for i, j, c in edges:
            a, b = sorted((i, j))
            if b < n:
                if (k >> a ^ k >> b) & 1:
                    H[k, k] += c
                    H[k ^ (1 << a) ^ (1 << b), k] -= c
            else:
                angle = theta if b == n else 0.
                H[k, k] += c*(math.cos(angle) if ((k >> a) & 1) else math.sin(angle))**2
                H[k ^ (1 << a), k] -= c*math.cos(angle)*math.sin(angle)
    return H


def tilted(n, edges, z):
    N = 2**n
    L = np.zeros((N, N))
    for k in range(N):
        x = [(k >> i) & 1 for i in range(n)] + [1, 0]
        for i, j, c in edges:
            if x[i] == x[j]:
                continue
            a, b = sorted((i, j))
            target = k ^ (1 << a)
            if b < n:
                target ^= (1 << b)
            L[k, k] -= c
            L[target, k] += c*(z if b == n else 1.)
    return np.max(np.linalg.eigvals(L).real)


def read_exact():
    for network in json.loads((HERE/"exact.json").read_text(encoding="utf8"))["exact_networks"]:
        edges = [(a, b, float(F(c))) for a, b, c in network["edges"]]
        yield network, edges


def fields():
    table = []
    for g, edges in read_exact():
        n, G, eps, B, c6 = g["n"], *[float(F(g[t])) for t in ("G", "excess", "B", "C6")]
        h = [float(F(t)) for t in g["h"]]
        for j in range(1, 33):
            theta = ANGLE*j/32
            R, T = incidence(n, edges, theta, h)
            assert R <= 4/9*theta**6*c6+1.e-13
            H = physical(n, edges, theta)
            E = eigvalsh(H, subset_by_index=[0, 0])[0]
            D = theta**2-E/G
            assert D >= eps*theta**4/7-1.e-11
            correction = G*D-T
            assert correction >= max(R, theta**4*B/20)-1.e-11
            if j == 32:
                lo, hi = [float(F(t)) for t in g["normalized_decay_bracket"]]
                assert lo-1.e-10 <= E/G <= hi+1.e-10
                diff = ""
            else:
                diff = abs(E+tilted(n, edges, math.cos(theta)**2))
                assert diff < 2.e-9
            table.append(dict(case=g["name"], angle_fraction=j/32, theta=theta,
                              epsilon=eps, E=E, defect=D, ratio=D/(eps*theta**4), T=T,
                              R=R, theta4_B=theta**4*B, unnormalized_remainder=correction,
                              tilted_difference=diff))
    save("angles", table)
    print("fields", len(table), "max interior mismatch",
          max(t["tilted_difference"] or 0 for t in table), "min ratio", min(t["ratio"] for t in table))


if __name__ == "__main__":
    fields()
    scan()
