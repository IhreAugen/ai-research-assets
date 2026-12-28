"""Global finite lower bounds by integer Bernstein subdivision on the resistance simplex."""
import csv
import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
from finite import HERE, stream_cost
from local import isolate


def polynomial(n):
    """Three times two determinants. Homogeneous degrees N+3 and N."""
    import sympy as s
    r = s.symbols("r0:"+str(n+1))
    vertices = list(combinations(range(n+1),2))
    inner = [p for p in vertices if p[1] > p[0]+1]
    fixed = {p:sum(r[:p[1]]) for p in vertices if p not in inner}
    N = len(inner)
    T = s.zeros(N+1)
    for i,j in vertices:
        for k,l,w in ((i,j+1,r[i]),(i+1,j,r[j])):
            if (k,l) not in vertices:
                continue
            b = s.zeros(N+1,1)
            for node,sign in [((i,j),1),((k,l),-1)]:
                if node in fixed:
                    b[N] += sign*fixed[node]
                else:
                    b[inner.index(node)] += sign
            T += w*b*b.T
    T[N,N] += sum(x**3 for x in r)/3
    P = s.Poly(3*T.to_DM().det().as_expr(), *r, domain="ZZ")
    D = s.Poly(3*T[:N,:N].to_DM().det().as_expr(), *r, domain="ZZ")
    assert P.total_degree() == N+3 and D.total_degree() == N
    assert P.is_homogeneous and D.is_homogeneous
    # Spot check against a separate exact minimization at asymmetric rates.
    weights = [Q(i+1,(n+1)*(n+2)//2) for i in range(n+1)]
    A = Q(P(*weights))/Q(D(*weights))
    assert Q(1,3)+2*A == stream_cost(weights)
    return P,D


def indices(n,k):
    if n == 1:
        yield (k,)
    else:
        for j in range(k+1):
            for tail in indices(n-1,k-j):
                yield (j,)+tail


def initial(n,P,D,theta):
    degree = int(P.total_degree())
    # Clear all denominators, multiply each ordinary coefficient by alpha factorial.
    test = P*(theta.denominator*2*n) - D*(sum(P.gens)**3)*theta.numerator
    data = {key:int(value) for key,value in test.terms()}
    powers = list(indices(n+1, degree))
    values = [data.get(k,0)*prod(map(factorial,k)) for k in powers]
    return values,powers,degree


def certify(n):
    P,D = polynomial(n)
    result = isolate(n,P,D)
    center = result["center"]
    size = result["denominator"]
    radius = result["box_radius"]
    B, powers, degree = initial(n,P,D,Q(result["upper"]))
    print(n, "box check passed", result, flush=True)
    idx = {key:i for i,key in enumerate(powers)}
    @lru_cache(None)
    def groups(i,j):
        lines = []
        for alpha in powers:
            if alpha[i]:
                continue
            line = []
            for k in range(alpha[j]+1):
                key = list(alpha)
                key[j] -= k
                key[i] += k
                line.append(idx[tuple(key)])
            lines.append(line)
        return lines

    leaves, inside, depth = 0, 0, 0
    def branch(vertices, co, level):
        nonlocal leaves, inside, depth
        assert level <= 200
        nonnegative = min(co) >= 0
        if nonnegative or all(abs(x*size-(y << level)) <= radius << level
                              for row in vertices for x,y in zip(row,center)):
            leaves += 1
            depth = max(depth,level)
            inside += int(not nonnegative)
            return
        # Vertices use a common denominator 2^level. Longest edge, lexicographic tie.
        _,i,j = max((sum((x-y)**2 for x,y in zip(vertices[i],vertices[j])),i,j)
                    for i,j in combinations(range(n+1),2))
        left,right = [0]*len(co),[0]*len(co)
        for line in groups(i,j):
            work = [co[p] for p in line]
            # de Casteljau at 1/2. A common factor 2^degree keeps integers.
            for k,x in enumerate(line):
                left[x] = work[0] << (degree-k)
                right[line[-1-k]] = work[-1] << (degree-k)
                if len(work)>1:
                    work = [a+b for a,b in zip(work,work[1:])]
        mid = [x+y for x,y in zip(vertices[i],vertices[j])]
        a = [[2*x for x in row] for row in vertices]
        b = a[:]
        a[i], b[j] = mid, mid
        branch(a,left,level+1)
        branch(b,right,level+1)
    vertices = [[int(i==j) for i in range(n+1)] for j in range(n+1)]
    branch(vertices,B,0)
    assert leaves > inside > 0
    return dict(n=n,**result,degree=degree,coefficients=len(B),
                leaves=leaves,inside=inside,max_depth=depth)


def main():
    with (HERE/"attainable.csv").open(encoding="utf-8", newline="") as f:
        fits = {int(r["n"]):Q(r["n_excess_upper"]) for r in csv.DictReader(f)
                if r["method"] == "fit"}
    out = []
    for n in (4,5):
        result = certify(n)
        assert 0 < fits[n]-Q(result["lower"]) < Q(1,10**11)
        result["fitted_bound"] = str(fits[n])
        out.append(result)
        print(result,flush=True)
    (HERE/"finite_bounds.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8",newline="\n")


if __name__ == "__main__":
    main()
