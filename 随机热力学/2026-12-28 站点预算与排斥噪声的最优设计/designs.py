"""Feasible serial designs. Exact upper bounds from rational rounded face currents."""
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

from fractions import Fraction as Q
from itertools import combinations, accumulate
import json
import lzma
import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from enclose import witnesses, meshes, M, HERE
from finite import write, stream_cost, evaluate, path


SCALE = 10**12
SIZES = (2,3,4,5,6,8,10,12,16,24,32,48,64,96,128)


class Channel:
    def __init__(self, n):
        self.n = n
        pairs = list(combinations(range(1, n+1), 2))
        lab = {q:j for j,q in enumerate(pairs)}
        left, right, ix = [], [], []
        for i in range(n+1):
            for j in range(1,n+1):
                if j in (i, i+1):
                    continue
                left.append(lab.get(tuple(sorted([i,j])),len(lab)))
                right.append(lab.get(tuple(sorted([i+1,j])),len(lab)))
                ix.append(i)
        m = len(ix)
        self.ix = np.asarray(ix)
        row, col = np.repeat(np.arange(m),2), np.stack([left,right],1).ravel()
        self.D = coo_matrix((np.tile([1.,-1.],m),(row,col)),
                            shape=(m,len(lab)+1)).tocsr()[:,:-1]
        self.diag = [lab[i,i+1] for i in range(1,n)]

    def fg(self,r):
        w = 1/r[self.ix]
        mat = self.D.T@self.D.multiply(w[:,None])
        b = np.zeros(mat.shape[0])
        b[self.diag] = r[1:-1]
        u = spsolve(mat.tocsc(), b)
        current = (self.D@u)*w
        A = r@(r*r)/3+b@u
        g = r*r+np.bincount(self.ix,current**2,minlength=len(r))
        g[1:-1] += 2*u[self.diag]
        return A, g, u

    def fit(self):
        def objective(x):
            r = x/x.sum()
            A, g, u = self.fg(r)
            return 2*self.n*A, 2*self.n*(g-g@r)/x.sum()
        sol = minimize(objective, np.ones(self.n+1), jac=True, bounds=[(1.e-6,100)]*(self.n+1),
                       method="L-BFGS-B", options=dict(gtol=2.e-12,ftol=1.e-15,
                                                     maxiter=300,maxls=100))
        assert sol.success and max(abs(sol.jac)) < 1.e-7
        return sol.x/sol.x.sum(), max(abs(sol.jac)), sol.nit


def rational_stream(r, u):
    # Values reconstructed by integrating the horizontal current of the two-site solve.
    n = len(r)-1
    h = list(accumulate(r, initial=0))
    Z = np.zeros((n+2,n+2))
    i,j = np.triu_indices(n,1)
    Z[i+1,j+1] = u
    psi = {}
    for i in range(n):
        psi[i,i+1] = h[i+1]
        for j in range(i+1,n):
            psi[i,j+1] = psi[i,j]+int(round(SCALE*SCALE*(Z[i+1,j+1]-Z[i,j+1])/r[i]))
    return psi


def evaluate_int(n, r, f):
    assert sum(r) == SCALE and min(r) > 0
    assert all(f[i-1,i] == sum(r[:i]) for i in range(1,n+1))
    total = sum(x**3 for x in r)
    for i in range(n+1):
        total += 3*r[i]*sum((f[i,j+1]-f[i,j])**2 for j in range(i+1,n))
        total += 3*r[i]*sum((f[j+1,i]-f[j,i])**2 for j in range(i-1))
    return Q(2*n*total, 3*SCALE**3)


def quantile_design(n, z, weights):
    # Piecewise constant site density proportional to the rounded upper certificate.
    C = list(accumulate(weights,initial=Q(0)))
    assert C[-1] == 1
    h = [Q(0)]
    j = 0
    for i in range(1,n+1):
        p = Q(i,n+1)
        while C[j+1] < p:
            j += 1
        x = (z[j]+(z[j+1]-z[j])*(p-C[j])/weights[j])/z[-1]
        h.append(x)
    h.append(Q(1))
    return np.array([float(y-x) for x,y in zip(h,h[1:])])


def main():
    _, _, profile = witnesses()
    _, z = meshes(M)
    designs, bounds, faces = [], [], []
    for n in SIZES:
        model = Channel(n)
        baseline = 2*n*model.fg(np.ones(n+1)/(n+1))[0]
        assert abs(baseline-n/(3*(n+1))) < 2.e-10
        fit, residual, it = model.fit()
        trial = quantile_design(n,z,profile)
        for method, r in (("fit",fit),("quantile",trial)):
            h = np.rint(np.cumsum(r)*SCALE).astype(np.int64).tolist()
            assert h[-1] == SCALE
            dr = [b-a for a,b in zip([0]+h,h)]
            A, g, u = model.fg(np.array(dr)/SCALE)
            psi = rational_stream(dr, u)
            up = evaluate_int(n,dr,psi)
            assert abs(float(up)-2*n*A) < 1.e-9
            if n <= 8:
                exact_r = [Q(k,SCALE) for k in dr]
                via_faces = stream_cost(exact_r)
                assert via_faces == evaluate(n,path(exact_r))[0]
                assert 0 <= up-n*(via_faces-Q(1,3)) < Q(1,10**16)
            designs.extend(dict(n=n,method=method,i=i,drop=x,denominator=SCALE)
                           for i,x in enumerate(dr))
            faces.extend(dict(n=n,method=method,i=i,j=j,psi=v) for (i,j),v in psi.items())
            bounds.append(dict(n=n,method=method,uniform=str(Q(n,3*(n+1))),
                               n_excess_upper=str(up),decimal_upper=-((-up*10**11)//1),
                               denominator=10**11,iterations=it if method=="fit" else "",
                               projected_residual="%.3e"%residual if method=="fit" else ""))
            print(n,method,float(up),flush=True)
    write("resistances.csv",designs)
    write("attainable.csv",bounds)
    # Every independent stream value is retained, in the nested loop order.
    payload = [item["psi"] for item in faces]
    with lzma.open(HERE/"faces.json.xz","wb",preset=6) as out:
        out.write(json.dumps(payload,separators=(",", ":")).encode("utf-8"))


if __name__ == "__main__":
    main()
