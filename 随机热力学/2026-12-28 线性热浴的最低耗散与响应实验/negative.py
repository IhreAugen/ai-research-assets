"""Two rejected checks, retained with rational counterexamples."""
from fractions import Fraction as Q
from exact import geo, eye, mat, mul, plus, sym, scale, inverse, dump


def test(rows):
    failures={}
    for case in ["passive","first"]:
        # A negative principal minor rejects the old P < 2 I check.
        P=mat(rows[case]["P"])
        u=plus(scale(2,eye(4)),P,-1)
        minor=u[2][2]*u[3][3]-u[3][2]**2
        assert minor<0
        inverse(plus(scale(3,eye(4)),P,-1))
        failures[case]=minor
    # Equal readings at rates 1 and 4. Use c=2, m=18, b=10.
    # To use rationals only choose R=1/4 and rescale the last hidden axis.
    b,c,m,r=map(Q,[10,2,18,"1/4"])
    A=mat([[1,1,0],[0,b,1],[0,-m,c]])
    P=mat([[1,0,0],[0,1,0],[0,0,m]])
    v=geo(A,P)[0]
    w=m*(b+c)/(b*c)
    wrong=w+(1+b+m/c)*r/(b-r)
    correct=w+(1+b+m/b)*r/(b-r)
    assert v==correct and wrong!=v
    assert all(r/(s+b+m/(s+c))==r/(b+c+1+4) for s in (1,4))
    out=dict(minor_2I_minus_P=failures,drift=A,covariance=P,measured=r/(b+c+1+4),
             direct=v,rejected=wrong,corrected=correct)
    dump("negative",out)


if __name__=="__main__":
    from exact import probes
    test(probes()["rows"])
