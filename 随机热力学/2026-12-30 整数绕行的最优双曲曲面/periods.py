"""Rational period bookkeeping on the ring and the sharp two-integer test."""
import itertools
from fractions import Fraction as Q
from scalar import table

def ring(K):
    # A complete graph is used only to test every possible matching edge.
    a=[Q(-j,K) for j in range(K)]
    base=[1 if j==K-1 else 0 for j in range(K)]
    def d(i,j,curve=0):
        return curve+a[i]-a[j]
    edges=[d(i,(i+1)%K,base[i]) for i in range(K)]
    assert sum(edges)==1 and set(edges)=={Q(1,K)}
    assert sum(x*x for x in edges)==Q(1,K)
    for i,j in itertools.combinations(range(K),2):
        chord=d(i,j)
        naive=sum(edges[i:j])
        cycle=naive-chord
        assert naive.denominator!=1 and cycle==0
        complement=sum(edges[j:]+edges[:i])+chord
        assert complement==1
        yield [K//2+1,K,i,j,str(chord),str(naive),cycle,complement,str(chord*chord)]

def threshold(n):
    # For each delta eliminate the free offset b by intersecting intervals.
    # y=K*s*sigma/(1+kappa), the inequalities are |n+delta+b| <= y(n+delta)^2.
    for i in range(1,n):
        d=Q(i,n)
        y=1/(d*d+(1-d)**2)
        b=y*d*d-d
        assert abs(d+b)==y*d*d and abs(d-1+b)==y*(d-1)**2
        for j in range(-20,21):
            assert abs(j+d+b)<=y*(j+d)**2
        assert 1<y<=2
        # For y below this the two intervals are disjoint.
        lower=y-Q(1,10**6)
        gap=1-lower*(d*d+(1-d)**2)
        assert gap>0
        yield [d,y,b,gap]

if __name__=='__main__':
    table("periods",["genus","K","source","target","correction","naive_period",
        "corrected_period","complement","energy_per_conductance"],
        itertools.chain.from_iterable(ring(k) for k in range(2,21,2)))
    table("rounding",["delta","minimum_y","offset","gap_below"],threshold(256))

def joint():
    for n in [2,4,6,8,10,12,14,16]:
        patterns={'equal':[1]*n,'ramp':list(range(1,n+1)),
                  'cluster':[1]*(n-1)+[9*n],'alternating':[3,1]*(n//2),
                  'powers':[2**m for m in range(n)]}
        for name,d0 in patterns.items():
            d=[Q(x,sum(d0)) for x in d0]
            D=sum(x*x for x in d)
            y=1/D
            revised=[x*x/D for x in d]
            assert sum(d)==sum(revised)==1
            pair=Q(0)
            for i in range(n):
                for j in range(i+1,n):
                    p=sum(d[i:j])
                    p1=sum(revised[i:j])
                    pair=max(pair,1/(p*p+(1-p)**2))
                    for k in range(-4,5):
                        assert abs(p1+k)<=y*(p+k)**2
            assert y>=pair
            if name=='equal':
                assert y==n and pair==2
            yield [n,name,' '.join(map(str,d)),D,y,pair,y-pair,
                   ' '.join(map(str,revised))]

if __name__=='__main__':
    table("joint",["punctures","pattern","forward_gaps","sum_squares","joint_threshold",
        "strongest_pair","improvement","new_gaps"], joint())
