"""Construct feasible fields for the two continuum bounds. Check them with enclose.py."""
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import csv
import json
import lzma
import numpy as np
from scipy.linalg import eigh_tridiagonal
from enclose import HERE, M, MULT, field, lower, upper, encode_row, meshes


def solve(x, p):
    # Solve A f P + P f A = 2 diag(w), P=diag(p), A the 1D stiffness matrix.
    d = np.diff(x)
    conductance = 1/d
    w = (d[1:]+d[:-1])/2
    a = (conductance[:-1]+conductance[1:])/p
    b = -conductance[1:-1]/np.sqrt(p[1:]*p[:-1])
    eig, V = eigh_tridiagonal(a, b, lapack_driver="stevd")
    V = V/np.sqrt(p[:, None])
    f = V@((2*((V.T*w)@V))/(eig[None, :]+eig[:, None]))@V.T
    f = (f+f.T+f[::-1, ::-1]+f[::-1, ::-1].T)/4
    f = np.pad(f, 1)
    D = conductance@(np.diff(f, axis=0)**2)[:, 1:-1]
    return f, D, w@np.diag(f)[1:-1]


def candidate(m):
    X, Z = meshes(m)
    x = np.array(X)/X[-1]
    z = np.array(Z)/Z[-1]
    p = np.sqrt(x[1:-1]*(1-x[1:-1]))*(x[2:]-x[:-2])
    p /= p.sum()
    for step in range(92):
        f, D, J = solve(x, p)
        err = max(abs(D/J-1))
        if step == 91 or err < 1.e-9:
            break
        p *= np.sqrt(D/J)
        p /= p.sum()
    # A trial stream function on the second grid. Diagonal data are imposed exactly.
    psi = np.zeros((m, m))
    for i in range(m-1):
        psi[i, i+1:] = z[i]+np.cumsum((f[i+1, i+1:-1]-f[i, i+1:-1])*p[i:])/(
            (x[i+1]-x[i])*(Z[-1]/X[-1]))
    psi = (psi+1-psi[::-1, ::-1].T)/2
    np.fill_diagonal(psi, z)
    def pack(grid, vals, stream):
        n = len(grid)-1
        rows = []
        for i in range(n//2+1):
            r = np.rint(vals[i, i:n+1-i]*(grid[-1]*MULT)).astype(np.int64).tolist()
            if stream:
                r[0] = grid[i]*MULT
                r[-1] = (grid[-1]*MULT)//2
            rows.append(encode_row(r))
        return rows
    source = dict(intervals=m, multiplier=MULT, potential=pack(X, f, False),
                  stream=pack(Z, psi, True))
    lo = lower(X, field(X, source["potential"], False))
    hi, _ = upper(Z, field(Z, source["stream"], True))
    stat = dict(M=m, iterations=step+1, lower=lo*10**10//1, upper=-((-hi*10**10)//1),
                denominator=10**10)
    return source, stat


def main():
    rows = []
    for m in (16, 32, 64, 128, 256, 512, M):
        source, stat = candidate(m)
        rows.append(stat)
        print(stat, flush=True)
    with lzma.open(HERE/"fields.json.xz", "wb", preset=6) as out:
        out.write(json.dumps(source, separators=(",", ":")).encode("utf-8"))
    with (HERE/"refinement.csv").open("w", encoding="utf-8", newline="") as out:
        w = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
