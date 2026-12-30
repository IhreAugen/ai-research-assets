"""Enclose exact half-neck derivatives and their eventual sign change."""
from fractions import Fraction as Q
from flint import arb,ctx
from scalar import table,val,fmt

def dn(k,tau,z):
    """Positive solution, value 1 and derivative 0 at pi/2, via Gauss 2F1."""
    A=(1+k+tau)/2
    B=(1+k-tau)/2
    C=arb(1)/2
    s,c=z.sin(),z.cos()
    u=c*c
    # c-a-b = -(k+1/2). Signal this exact integer relation also
    # when tau is rounded as a ball. It persists after differentiating.
    resonant=(k+arb(1)/2).is_integer()
    H=u.hypgeom_2f1(A,B,C,abc=resonant)
    Hp=A*B/C*u.hypgeom_2f1(A+1,B+1,C+1,abc=resonant)
    assert H>0 and Hp>0
    return 2*s*c*Hp/H-(k+1)*c/s

def samples():
    ctx.prec=464
    rows=[]
    for k in [Q(1,100),Q(1,20),Q(1,4),Q(49,100),Q(1,2),Q(51,100),Q(1),Q(5,2)]:
        a=val(k)
        for ratio in [Q(0),Q(1,2),Q(99,100)]:
            tau=val(ratio)*(1+a)
            for j in range(1,33):
                z=val(Q(1,2**j))
                D=dn(a,tau,z)
                diff=D-a/z
                assert diff>0 or diff<0
                if not ratio and j>=8:
                    assert diff>0
                if not ratio and k==Q(1,100) and j==1:
                    assert diff<0
                rows.append([str(k),str(ratio),j]+fmt(D,23)+fmt(diff,23))
    table('slopes',['kappa','tau_over_threshold','j','D_lo','D_hi','excess_lo','excess_hi'],rows)

    # Uniqueness of the root follows from the strictly increasing weighted derivative.
    roots=[]
    for a0 in [Q(1,100),Q(1,20),Q(1,4),Q(49,100),Q(1,2),Q(51,100),Q(1),Q(5,2)]:
        k=val(a0)
        l,r=Q(1,2**22),Q(15707,10000)
        def excess(z):
            return dn(k,arb(0),val(z))-k/val(z)
        assert excess(l)>0>excess(r)
        for _ in range(116):
            m=(l+r)/2
            a=excess(m)
            if a>0:
                l=m
            else:
                assert a<0
                r=m
        assert excess(l)>0>excess(r)
        roots.append([str(a0)]+fmt(val(l).union(val(r)),23))
    table("turning",["kappa","z_lo","z_hi"],roots)
if __name__=='__main__':
    samples()
