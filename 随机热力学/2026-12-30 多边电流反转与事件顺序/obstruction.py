"""A falsification of the stronger static inequality C <= (n-1) R.
The witness is a lower bound on C, never a lower bound on H minus V.
"""
from order import Q,Mat,Ball,plus,order,edges,pair,D,emit,record
def example(n,power):
    eps=Q(1,10**power)
    # triangular sawtooth: sums zero and changes by four units
    z=[min(i,n-i)*4-n for i in range(n)]
    # z[0]=-n, z[n/2]=n
    F,U=Mat(n,n),Mat(n,n)
    V=[1+eps*x for x in z]
    for i in range(n):
        plus(F,i,(i+1)%n,V[i],eps**4)
    h=[Q(1)]
    for i in range(n):
        h.append(h[-1]*(2-V[i])/V[i])
    assert h[-1]==1
    h.pop()
    d=[V[i]-V[i-1] for i in range(n)]
    for i in range(n//2):
        j=i+n//2
        assert d[i]==-d[j]
        plus(U,i,j,eps**3+max(0,-d[i]),eps**3+max(0,d[i]))
    G,P,T,V0,R,S=order(F,U)
    score=sum(Ball(d[i])*Ball(h[i]).log() for i in range(n))
    residual=sum(F[i,j]*(h[j]/h[i]-1) for i,j in edges(F))
    Ctest=score-Ball(residual)
    # A primal reversal also exists without optimizing a field. Reflect V about 1.
    Cup=sum(D(2-z,z) for z in V)
    assert Ctest>0 and Cup>Ctest and V0>0
    if n>=12:
        assert Ctest>Ball(n-1)*R
    assert Ball(n-2)*S>V0+Cup
    return dict(n=n,power=power,**pair('V',V0,18),**pair('R',R,20),
                **pair('dual',Ctest,20),**pair('primal',Cup,20),
                **pair('dual_R',Ctest/R),**pair('primal_R',Cup/R),
                **pair('H_over_S_cap',(V0+Cup)/S))
def main():
    data=[example(n,p) for n in range(4,25,2) for p in (3,4,5,6)]
    emit('obstruction',data)
    print(len(data),'reciprocal rings')
    print(data[18])
if __name__=='__main__':
    main()
