"""Fix all stationary fluxes. Vary only the positive holding masses.
Compute the scalar hit upper bound with a rational derivative bracket.
"""
from order import (Q,Ball,ctx,order,msum,diag,hits,pair,record,emit,edges,Mat)
from witness import model,rowtest

def bound(law,pi,S):
    """Strict concavity, derivative at each endpoint certified by fractions."""
    assert len(pi)==len(law) and sum(pi)==1 and min(pi)>0
    def deriv(t):
        return sum(p*b/(a+p*t) for (a,b,_),p in zip(law,pi))-1
    def value(t):
        return sum(Ball(b)*Ball(1+p*t/a).log() for (a,b,_),p in zip(law,pi))-Ball(t)
    x=Q(0)
    y=sum(b for a,b,_ in law)
    assert deriv(y)<0<deriv(x)
    for _ in range(188):
        t=(x+y)/2
        if deriv(t)>0:
            x=t
        else:
            y=t
    assert 0<deriv(x) and deriv(y)<=0 and y-x<Q(1,10**44)
    low=value(x)
    high=low+Ball((y-x)*deriv(x))
    assert low>0 and high>0
    return x,y,1+low.union(high)/S

def comparisons(L=2,power=6,ratios=(3,6,9,12,15,30)):
    ctx.prec=464
    F,U,h,r=model(3,L,False,2,power)
    G,P,T,V,R,S=order(F,U)
    law=list(hits(G,P))
    assert all(a==b for a,b,d in law[:3])
    assert all(a<b for a,b,d in law[3:])
    score,d=rowtest(F,U,h)
    n=len(d)
    weights=[max(Q(0),x)+Q(1,n) for x in d]
    weighted=[x/sum(weights) for x in weights]
    test=[('flat',[Q(1,n)]*n),('weighted',weighted)]
    for j in ratios:
        dust=Q(1,10**j)
        test.append(('dust'+str(j),[(1-L*dust)/3]*3+[dust]*L))
    data=[]
    bounds=[]
    for name,pi in test:
        p=diag(pi)
        W=diag([1/x for x in pi])*(F+U)
        # Solve the embedded visible-event problem again from the physical rates.
        assert p*W==F+U and msum(p*W)==msum((p*W).transpose())
        jump=diag([1/x for x in msum(W)])*W
        hide=Mat(n,n)
        for i,j in edges(F):
            hide[i,j]=jump[i,j]
        Qevent=(diag([Q(1)]*n)-hide).solve(jump-hide)
        assert Qevent==G*U
        assert jump==diag([1/x for x in msum(F+U)])*(F+U)
        left,right,cap=bound(law,pi,S)
        lower=(score-Ball(max(x/y for x,y in zip(d,pi))))/S
        if lower<1:
            lower=Ball(1)   # independent zero-eigenvalue test
        assert lower<cap
        bounds.append((lower,cap))
        data.append(dict(n=n,power=power,case=name,root_left=str(left),root_right=str(right),
             **pair('field_or_one',lower,15),**pair('scalar_upper',cap,15),
             **pair('excess',cap-1,55)))
    assert bounds[0][1]<bounds[1][0]
    assert all(bounds[i][1]>bounds[i+1][1] for i in range(2,len(bounds)-1))
    if power==6 and L==2:
        assert bounds[0][1]<Ball('2.660963042550')
        assert bounds[3][1]>Ball('1.1558279') and bounds[3][1]<Ball('1.155828')
        assert bounds[4][1]<Ball('1.000002')
        assert bounds[5][1]<1+Ball('1e-11')
        assert bounds[-1][1]<1+Ball('1e-46')
    return data

def main():
    data=[]
    for L in (1,2,3,4):
        data.extend(comparisons(L))
    assert len(data)==32
    emit('masses',data)
    for v in data:
        if v['n']==5:
            print(v['case'],v['field_or_one_lo'],v['scalar_upper_hi'])
if __name__=='__main__':
    main()
