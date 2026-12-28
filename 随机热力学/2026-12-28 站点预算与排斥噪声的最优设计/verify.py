"""Standard-library recheck. No search, floating-point arithmetic or outside inputs."""
import csv
from fractions import Fraction as Q
from itertools import accumulate
import json
import lzma
from enclose import HERE, M, MULT, field, meshes, read_data, witnesses, sqrt_up


def read(name):
    with (HERE/name).open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def integrate_by_triangle():
    # Independent integration of the two stored fields by individual triangles.
    saved = read_data()
    x, z = meshes(M)
    f = field(x,saved["potential"],False)
    p = field(z,saved["stream"],True)
    D, U = [0]*M, [0]*M
    for i,(a,b) in enumerate(zip(x,x[1:])):
        for j in range(M):
            # Full horizontal width of the bottom triangle at strip start.
            den = (b-a)*MULT**2*x[-1]
            D[j] += -((-10**18*(f[i+1][j]-f[i][j])**2)//den)
            U[j] += -((-10**18*(f[i+1][j+1]-f[i][j+1])**2)//den)
    assert D[1:] == U[:-1]
    trace = sum((f[i][i]+f[i+1][i+1])*(b-a) for i,(a,b) in enumerate(zip(x,x[1:])))
    J = Q(trace,2*x[-1]**2*MULT)
    lo = 2*J**2*10**18/max(max(D),max(U))
    h = [b-a for a,b in zip(z,z[1:])]
    cost = [0]*len(h)
    for i,dx in enumerate(h):
        for j in range(i,len(h)):
            dy = h[j]
            # Integrate both derivatives with their respective strip widths.
            for a,b in ([(i,j+1)] if i==j else [(i,j+1),(i+1,j)]):
                cost[i] += dy*(p[i+1][b]-p[i][b])**2
                cost[j] += dx*(p[a][j+1]-p[a][j])**2
    pieces = [sqrt_up(Q(v,2*z[-1]**3*MULT**2)) for v in cost]
    return lo, 2*sum(pieces)**2


def serial():
    with lzma.open(HERE/"faces.json.xz", "rt", encoding="utf-8") as f:
        vals = json.load(f)
    it = iter(vals)
    resistances = read("resistances.csv")
    total, data = 0, read("attainable.csv")
    for row in data:
        n = int(row["n"])
        raw = [z for z in resistances if z["n"] == row["n"] and z["method"] == row["method"]]
        assert [int(z["i"]) for z in raw] == list(range(n+1))
        r = [Q(int(z["drop"]),int(z["denominator"])) for z in raw]
        assert sum(r) == 1 and min(r)>0
        h = list(accumulate(r,initial=0))
        f = {(i,j):Q(next(it),10**12) for i in range(n) for j in range(i+1,n+1)}
        assert all(f[i,i+1] == h[i+1] for i in range(n))
        west, north = {}, {}
        A = sum(x**3 for x in r)/3
        for i in range(1,n):
            for j in range(i+1,n+1):
                w = f[i-1,j]-f[i-1,j-1]
                b = f[i,j]-f[i-1,j]
                west[i,j], north[i,j] = w, b
                A += r[i-1]*w*w+r[j]*b*b
        for (i,j), w in west.items():
            incoming = west.get((i+1,j),0)+north.get((i,j-1),0)
            assert w+north[i,j]-incoming == (r[i] if j==i+1 else 0)
        bound = 2*n*A
        assert bound == Q(row["n_excess_upper"]) < Q(row["uniform"]) == Q(n,3*(n+1))
        assert -((-bound*int(row["denominator"]))//1) == int(row["decimal_upper"])
        total += len(west)
    assert next(it,None) is None
    print("finite designs",len(data),"pair balances",total)


def main():
    serial()
    lower,upper,_ = witnesses()
    other_lo,other_hi = integrate_by_triangle()
    report = json.loads((HERE/"limit.json").read_text(encoding="utf-8"))
    assert Q(report["lower"]) == lower and Q(report["upper"]) == upper
    assert Q(report["gap"]) == upper-lower
    den = report["denominator"]
    assert lower*den//1 == other_lo*den//1 == report["lower_rounded"] == 3037590059
    assert upper == other_hi and -((-upper*den)//1) == report["upper_rounded"] == 3037604914
    print("two quadratures agree at 10 decimal places after outward rounding")


if __name__ == "__main__":
    main()
