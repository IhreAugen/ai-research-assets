"""Exact period transformations and analytic constants used in the interval checks."""
from tables import Q, Ball as A, pair, record, emit
import sympy as s
from math import factorial
def run():
    # Partial inversion with the sign change of the first basis element.
    u=s.I/s.sqrt(2)-s.Rational(1,2)
    z=s.Rational(1,2)
    J=s.zeros(4)
    J[:2,2:]=s.eye(2)
    J[2:,:2]=-s.eye(2)
    T=s.Matrix([[1,0,1,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])
    S=s.Matrix([[0,0,-1,0],[0,1,0,0],[1,0,0,0],[0,0,0,1]])
    R=s.diag(-1,1,-1,1)
    M=T.inv()*R*S
    assert M.T*J*M==J
    b=s.Matrix([[u,z],[z,u]])
    o=(M[:2,:2]*b+M[:2,2:])*(M[2:,:2]*b+M[2:,2:]).inv()
    target=s.Matrix([[-1+2*s.I*s.sqrt(2),1+s.I*s.sqrt(2)],
                     [1+s.I*s.sqrt(2),-1+2*s.I*s.sqrt(2)]])/3
    assert (o-target).applyfunc(s.simplify).is_zero_matrix
    # Holomorphic quadratic differentials dx^2/y^2 times 1,x,x^2.
    # Pullback by x -> i*x on this basis has factors i,-1,-i.
    assert all(s.simplify(s.I*s.I**j-1)!=0 for j in range(3))
    pi=A.pi()
    D=A(9)/16
    y=A('2.73')
    L=(1+(-y).exp())**2*(1+y)
    assert L<3*y*y/5 and L<9*pi*pi/20 and 4<9*pi*pi/20
    assert pi*(A(3).sqrt()-(A(7)/4).sqrt())>A('1.28')
    assert Q(625,1000)**15/factorial(15)<Q(1,10**14)
    assert Q(786,1000)**17/factorial(17)<Q(1,10**16)
    assert A(.866)<A(3).sqrt()/2
    vals=[('2pi',2*pi,6.283185307179586),
          ('5/(4pi^2)',5/(4*pi*pi),.12665147955292221),
          ('zeta(3)',A(3).zeta(),1.2020569031595943),
          ('phi_B',3*A(2).log()/4,.519860385419959),
          ('a',2*A(2).sqrt()/3,.9428090415820634),
          ('c',A(2).sqrt()/3,.4714045207910317),
          ('t',A(1)/3,.33333333333333333)]
    out=[]
    for key,val,dbl in vals:
        assert abs(val-dbl)<Q(1,2**50)
        out.append({'name':key,'center_binary64':dbl.hex(),**pair('value',val,23)})
    emit("units",out)
    record("period",{'symplectic_matrix':[[int(y) for y in x] for x in M.tolist()],
          'convention':'(A Omega + B)(C Omega + D)^(-1)',
          'reduced':[[str(y) for y in x] for x in target.tolist()],
          'stabilizer_eigenvalues':['i','-1','-i']})
    print(M)
if __name__=='__main__':run()
