"""Exact checks using the full counting matrix, an independent pair solve and layer identities."""
from itertools import combinations, product
from pathlib import Path
import json
import sympy as s

HERE = Path(__file__).resolve().parent
z, v = s.symbols("z v")
Q = s.Rational


def bonds(L, width):
    # Two pins numbered n and n+1, then L-1 bulk layers of equal width.
    n = (L-1)*width
    layers = [[n]] + [list(range(j*width, (j+1)*width)) for j in range(L-1)] + [[n+1]]
    return n, [(i, j, Q(1, len(a)*len(b))) for a, b in zip(layers, layers[1:])
               for i, j in product(a, b)]


def pair(n, edges):
    pins = (n, n+1)
    c = s.zeros(n+2)
    for i, j, rate in edges:
        c[i, j] += rate
        c[j, i] += rate
    K1 = s.diag(*list(c*s.ones(n+2, 1))) - c
    h = list(K1[:n, :n].inv()*c[:n, n])+[s.S.One, s.S.Zero]
    G, c4, c6 = [sum(r*(h[i]-h[j])**p for i, j, r in edges) for p in [2, 4, 6]]
    basis = list(combinations(range(n), 2))
    m = len(basis)
    K = s.zeros(m)
    source = s.zeros(m, 1)
    for t, (i, j) in enumerate(basis):
        source[t] = c[i, j]*(h[i]-h[j])**2
        for x, y in [(i, j), (j, i)]:
            for a in range(n+2):
                if a in (i, j):
                    continue
                K[t, t] += c[x, a]
                if a not in pins:
                    K[t, basis.index(tuple(sorted((a, y))))] -= c[x, a]
    assert K == K.T
    U = K.inv()*source if m else s.zeros(0, 1)
    assert K*U == source
    B = (U.T*source)[0]
    return G, c4, c6, B, h, U


def full(n, edges):
    """Column generator. The last two labels are source and drain."""
    N = 2**n
    M, H = s.zeros(N), s.zeros(N)
    for state in range(N):
        x = [(state >> i) & 1 for i in range(n)] + [1, 0]
        for i, j, rate in edges:
            if x[i] == x[j]:
                continue
            a, b = sorted((i, j))
            target = state ^ (1 << a)
            if b < n:
                target ^= (1 << b)
                H[target, state] -= rate
            H[state, state] += rate
            M[state, state] -= rate
            M[target, state] += rate*(z if b == n else 1)
    return M, H


def check(name, n, edges, layer=None):
    G, c4, c6, B, h, U = pair(n, edges)
    if layer is not None:
        L, w = layer
        assert G == 1/s.Integer(L)
        assert B/G == Q((L-1)*(L-2), 6*L**2*(L*w-1))
        for p, (i, j) in enumerate(combinations(range(n), 2)):
            a, b = i//w+1, j//w+1
            assert U[p] == Q(2*a*(L-b)-L*(a == b), 2*(L*w-1)*L**2)
    M, H = full(n, edges)
    M0, J = M.subs(z, 1), M.diff(z)
    N = M.rows
    one = s.ones(1, N)
    assert one*M0 == s.zeros(1, N) and H == H.T
    inv = (M0+s.ones(N, N)).inv()
    pi = inv*one.T
    assert min(pi) > 0 and (one*J*pi)[0] == G and M0*pi == s.zeros(N, 1)
    dpi = inv*(G*s.eye(N)-J)*pi
    assert (one*dpi)[0] == 0
    eps = 1+2*(one*J*dpi)[0]/G-Q(1, 3)
    assert eps == (2*c4/3+2*B)/G
    A = -M.subs(z, 0)
    assert all(A[i, j] == 0 for i, j in product(range(N), repeat=2)
               if i.bit_count() > j.bit_count())
    polys = []
    for k in range(n+1):
        ids = [i for i in range(N) if i.bit_count() == k]
        block = H.extract(ids, ids)
        assert block == A.extract(ids, ids)
        poly = block.charpoly(v).as_expr()
        assert all(root[0][0] > 0 for root in s.polys.polytools.intervals(
            s.Poly(poly, v), eps=Q(1, 10**16)))
        polys.append(poly)
    assert s.expand(s.prod(polys)-A.charpoly(v).as_expr()) == 0
    interval = min(s.polys.polytools.intervals(s.Poly(p, v), eps=Q(1, 10**16))[0][0]
                   for p in polys)
    return dict(name=name, n=n, edges=edges, h=h, G=G, C4=c4, C6=c6, B=B,
                excess=eps, pair_lex=list(U), normalized_decay_bracket=[t/G for t in interval],
                sector_polynomials=[str(s.factor(p)) for p in polys])


def algebra():
    L, w, a = s.symbols("L w a", positive=True)
    u = lambda a, b: a*(L-b)
    diag = lambda a: u(a, a)-L/2
    assert s.expand(2*diag(a)-u(a-1, a)-u(a, a+1)) == 0
    out = 2*u(a, a+1)-u(a-1, a+1)-u(a, a+2)
    inward = 2*u(a, a+1)-diag(a)-diag(a+1)
    assert s.simplify((out+(1-1/w)*inward)/w - (w*L-1)/w**2) == 0
    assert s.simplify(s.summation(u(a, a+1), (a, 1, L-2))-L*(L-1)*(L-2)/6) == 0
    # Coefficients of g''(x) on the smooth open arc.
    x = s.symbols("x", positive=True)
    sine = s.sin(x/2)
    assert s.trigsimp(s.diff(2/(1+sine), x, 2)-(1-sine/2)/(1+sine)**2) == 0
    # Parity on 6k nodes, tested as exact arithmetic in the Fourier basis.
    tests = []
    for k in range(2, 17):
        m = 2*k
        def mean(n, parity):
            return sum((1-Q(abs(r), m))*(-1)**(parity*((r+n)//(3*k)))
                       for r in range(-m+1, m) if (r+n) % (3*k) == 0)
        def moment(d, parity):
            return sum(s.binomial(2*d, d+n)*mean(n, parity)/4**d for n in range(-d, d+1))
        xp = [[moment(d, parity) for d in range(k+2)] for parity in range(2)]
        assert xp[0][0] == 1 and xp[0][1] == 1-Q(1, 4*k)
        assert xp[0][:k+1] == xp[1][:k+1] and xp[0][-1] > xp[1][-1]
        tests.append(dict(k=k, even=xp[0], odd=xp[1]))
    return tests


if __name__ == "__main__":
    graphs = [check("single", 1, [(1, 0, 2), (0, 2, 3)]),
              check("double", 2, [(2, 0, 1), (0, 1, 7), (1, 3, 3)]),
              check("bridge", 4, [(4, 0, 2), (4, 1, 5), (0, 2, 3), (1, 3, 11),
                                  (1, 2, 7), (0, 3, 1), (2, 5, 2), (3, 5, 4)]),
              check("tied", 3, [(3, 0, 1), (0, 4, 1), (3, 1, 2),
                                (1, 4, 2), (0, 1, 25), (1, 2, 3)])]
    for L, w in [(2, 3), (3, 2), (4, 1), (5, 1), (4, 2), (3, 3)]:
        graphs.append(check(f"L{L}w{w}", *bonds(L, w), (L, w)))
    result = dict(exact_networks=graphs, parity_moments=algebra())
    (HERE/"exact.json").write_text(json.dumps(result, indent=2, default=str)+"\n",
                                   encoding="utf-8", newline="\n")
    print(len(graphs), "full matrix checks and 15 exact Fourier moment comparisons passed")
