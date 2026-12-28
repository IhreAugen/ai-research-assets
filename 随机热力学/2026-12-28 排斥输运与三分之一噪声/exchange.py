"""Finite exchange rates at the two opposite corners of a reflecting square."""
from boxes import geometry, electrostatic, solve_pairs, np, sp, spsolve
from certify import evaluate, F, write


def soft(L, A, B):
    shape, bulk, pins, boundary, u, v = geometry(2, L, "a")
    N = L*L
    adj = sp.csr_matrix((np.ones(len(u)), (u, v)), shape=(N, N))
    adj += adj.T
    rates = np.zeros(N)
    rates[pins] = [1/A, 1/B]
    T = (sp.diags(np.asarray(adj.sum(axis=1)).ravel()+rates)-adj).tocsr()
    rhs = np.zeros(N)
    rhs[0] = 1/A
    h = spsolve(T, rhs)
    G = (1-h[0])/A
    R = 1/G
    assert abs(G-h[-1]/B) < 2e-11
    d = abs(h[u]-h[v])
    P = np.minimum(h[u], h[v])-h[u]*h[v]
    contact = (2/3)*(A**3+B**3)/R**3
    loc = (2/3)*np.sum(d**4)*R
    upper = 2*np.sum(P*d**3/(1-d))*R
    row = dict(L=L, A=A, B=B, G=G, R=R, contact=contact, local=contact+loc,
               pair_upper=upper, cap=1/3+contact+loc+upper)
    row = solve_pairs(T, h, row)
    row["rescaled_bulk"] = (row["pair"]+loc)*R**3
    row["bulk_upper"] = (np.sum(d**3)/2+np.sum(d**4)/6)*R
    assert row["pair"]+loc <= row["bulk_upper"]+1.e-12
    assert row["indicator"] < 1e-8
    if L == 4:
        edges = [(int(x), int(y), F(1)) for x, y in zip(u,v)]
        exact_A, exact_B = (F(x).limit_denominator(100000) for x in (A, B))
        assert abs(float(exact_A)-A)+abs(float(exact_B)-B) < 1e-12
        edges += [(0,N,1/exact_A), (N-1,N+1,1/exact_B)]
        expected = evaluate(N, edges)
        assert abs(row["F"]-float(expected["F"])) < 1.e-10
    return row


def main():
    results = []
    for L in (4, 6, 8, 12, 16, 20):
        *_, static = electrostatic(2, L, "a")
        R0 = static["R"]
        cases = [("fixed", 1., 1.), ("balanced", R0, R0),
                 ("unequal", R0, 2*R0), ("one_slow", R0**2, 1.)]
        for kind, A, B in cases:
            row = soft(L, A, B)
            assert abs(row["R"]-R0-A-B) < 1e-9
            results.append(dict(case=kind, R0=R0, **row))
            print(kind, L, "%.9f" % row["F"], flush=True)
    write("exchange.csv", results)


if __name__ == "__main__":
    main()
