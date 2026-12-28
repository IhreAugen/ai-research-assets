"""Count injections directly on 2^n configurations. No pair reduction in this solve."""
from fractions import Fraction as Q
from math import lcm
import json
import sympy as sp
from finite import HERE, evaluate, path, write


def cumulants(n, edges, a, b):
    """One shared exact inverse for stationarity and the derivative of the right eigenvector."""
    N = 1 << n
    rows = [[] for _ in range(N)]
    scale = 1
    for x in range(N):
        for i,j,c in edges:
            if i == 0 or j == n+1:
                pin = j == n+1
                pos = i-1 if pin else j-1
                occupied = (x >> pos) & 1
                rho = a if pin else b
                y = x ^ (1 << pos)
                rate = c*((1-rho) if occupied else rho)
                inc = (1-2*occupied) if pin else 0
            else:
                if ((x >> (i-1)) ^ (x >> (j-1))) & 1 == 0:
                    continue
                y = x ^ (1 << (i-1)) ^ (1 << (j-1))
                rate = c
                inc = 0
            if rate:
                rows[x].append((y,rate,inc))
                scale = lcm(scale,rate.denominator)
    M = sp.zeros(N)
    D = sp.zeros(N)
    e = sp.ones(N,1)
    k = sp.zeros(N,1)
    for x,row in enumerate(rows):
        for y,r,u in row:
            w = r*scale
            assert w.denominator == 1
            M[x,x] -= int(w)
            M[x,y] += int(w)
            D[x,y] += int(w)*u
            k[x] += int(w)*u*u
    # Stabilize the zero mode with the rank-one matrix e e^T.
    assert M*e == sp.zeros(N,1)
    inv = (M+e*e.T).inv(method="DM")
    pi = e.T*inv
    assert pi*e == sp.ones(1,1) and pi*M == sp.zeros(1,N)
    assert all(t >= 0 for t in pi)
    j = D*e
    I = (pi*j)[0]
    f = inv*(e*I-j)
    assert M*f == e*I-j
    # Only the second derivative requires centering at pi, not at a uniform vector.
    V = (pi*(k+2*(D*f-I*f)))[0]
    return Q(I)/scale,Q(V)/scale


def main():
    with (HERE/"finite_bounds.json").open(encoding="utf-8") as inp:
        records = json.load(inp)
    output = []
    def compare(n,edges,name,expected=None):
        F,U,h = evaluate(n,edges)
        if expected is not None:
            assert F == expected
        for a,b in [(Q(1),Q(0)),(Q(4,5),Q(1,3))]:
            I,V = cumulants(n,edges,a,b)
            assert I == a-b
            assert V == a*(1-a)+b*(1-b)+(a-b)**2*F
            output.append(dict(n=n,states=1<<n,case=name,a=a,b=b,I=I,V=V,F=F))
    for t in (Q(0),Q(1,8),Q(1,4),Q(1,2),Q(3,4),Q(7,8),Q(15,16)):
        edges = [(0,1,3*(1-t)),(1,2,3*(1-t)),(2,3,Q(3)),(0,2,3*t/2)]
        compare(2,[w for w in edges if w[2]],"bypass-"+str(t),Q(4,9)+t/(3*(4-t)))
    for n in range(1,6):
        compare(n,path([Q(1,n+1)]*(n+1)),"uniform",Q(1,3)+Q(1,3*(n+1)))
    for r in records:
        n = r["n"]
        center = [Q(x,r["denominator"]) for x in r["center"]]
        assert sum(center)==1 and min(center)>0
        assert Q(r["lower"]) < Q(r["trial"]) < Q(r["upper"])
        compare(n,path(center),"isolating-center",Q(1,3)+Q(r["trial"])/n)
    print("configuration counts",len(output),"maximum states",max(x["states"] for x in output))
    write("micro.csv",output)


if __name__ == "__main__":
    main()
