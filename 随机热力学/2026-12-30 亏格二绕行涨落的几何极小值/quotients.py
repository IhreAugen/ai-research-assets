"""Exact checks of the elliptic-quotient calculation, with no Fourier coefficients."""
import sympy as s
from itertools import combinations
from tables import Ball as A, emit, pair, record, Q, BASE
import json
def run():
    x=s.Symbol("x")
    f=lambda x:x*(x**4-1)
    T=lambda x:(x+1)/(x-1)
    u=lambda x:2*s.sqrt(2)/(x-1)**3
    assert all(s.simplify(z)==0 for z in
        (T(T(x))-x,f(T(x))-u(x)**2*f(x),u(T(x))*u(x)-1))
    # Pullback matrices on (dx/y,x dx/y), allowing a scalar unit.
    H=s.Matrix([[1,-1],[-1,-1]])/s.sqrt(2)
    assert (H*s.Matrix([1,x])-T(x).diff(x)/u(x)*s.Matrix([1,T(x)])).applyfunc(s.simplify).is_zero_matrix
    assert H**2==s.eye(2) and H.det()==-1
    R=s.diag(1,s.I)
    P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
    def rotation(h):
        return s.Matrix(3,3,lambda i,j:s.simplify(s.trace(P[i]*h*P[j]*h.adjoint())/2))
    r,t=rotation(R),rotation(H)
    assert r**4==t**2==s.eye(3)
    W=s.symbols("w:6")
    M=s.Matrix([[W[0],W[3],W[4]],[W[3],W[1],W[5]],[W[4],W[5],W[2]]])
    eq=list(r*M*r.T-M)+list(t*M*t.T-M)+[s.trace(M)-s.Rational(1,4)]
    assert s.linsolve(eq,W)==s.FiniteSet(tuple([s.Rational(1,12)]*3+[0]*3))
    names=["0","inf","1","-1","i","-i"]
    branches=[0,s.oo,1,-1,s.I,-s.I]
    points=[s.Matrix([0,0,1]),s.Matrix([0,0,-1]),s.Matrix([1,0,0]),s.Matrix([-1,0,0]),
            s.Matrix([0,1,0]),s.Matrix([0,-1,0])]
    sw=[points.index(t*v) for v in points]
    rot=[points.index(r*v) for v in points]
    def evalT(z):
        return 1 if z==s.oo else s.oo if z==1 else s.simplify(T(s.sympify(z)))
    assert all(branches[sw[i]]==evalT(branches[i]) for i in range(6))
    assert sw==[3,2,1,0,5,4]
    # Generate the induced group and the orbits of unordered pairs.
    G={tuple(range(6))}
    while True:
        G1=G|{tuple(f[g[i]] for i in range(6)) for f in (rot,sw) for g in G}
        if G1==G:break
        G=G1
    assert len(G)==24
    assert {g[0] for g in G}==set(range(6))
    assert len({tuple(sorted((g[0],g[2]))) for g in G})==12
    assert len({tuple(sorted((g[0],g[1]))) for g in G})==3
    # Measured in units of log 2. Variables are integral on the graph,
    # row sum, adjacent pair, opposite pair, invariant.
    I,W,E,O,K=s.symbols("I W E O K")
    equations=[6*I+K-(-2*I-K),W+I-1,W-(4*E+O),2*(O-E)-s.Rational(1,2),
               W-(2*E+O)/3-K/3-s.Rational(2,3)]
    result=s.solve(equations,(I,W,E,O,K),dict=True)
    assert len(result)==1
    sol=result[0]
    assert sol[K]==s.Rational(3,4)
    assert sol[O]==s.Rational(7,16) and sol[E]==s.Rational(3,16)
    rows=[]
    for i,j in combinations(range(6),2):
        opposite=points[i].dot(points[j])==-1
        rows.append(dict(a=names[i],b=names[j],kind='opposite' if opposite else 'adjacent',
                 paired=int(sw[i]==j),green_over_log2=str(sol[O if opposite else E])))
    emit('pairs',rows)
    # The enclosure from shell enumeration is a check, never an input
    # to the symbolic calculation.
    phi=3*A(2).log()/4
    b=json.loads((BASE/'bolza.json').read_text(encoding='utf8'))
    assert A(b['bolza_phi_lo'])<phi<A(b['bolza_phi_hi'])
    pi=A.pi()
    record('exact',{'solution_in_units_log2':{str(k):str(v) for k,v in sol.items()},
        'rotations':len(G),'relations':[str(x) for x in equations],
        'complementary_shift':'-phi/6','matrix_per_component':'phi/12',
        **pair('phi',phi,35), **pair('long_time',phi/(6*pi),30),
        **pair('directional_kurtosis',phi/(2*pi),30),
        **pair('low_speed',phi/(48*pi),30),
        **pair('difference_from_printed',A('.51986038541995901150')-phi,32)})
    print('Exact linear system:',sol)
if __name__=='__main__':
    run()
