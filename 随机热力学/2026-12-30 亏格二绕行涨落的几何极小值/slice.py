"""An illustrative one-dimensional path through the rigorous search domain.
The grid is for visualization. No interpolation is used in the minimum proof.
"""
from tables import Ball as A, Q, ctx, emit, pair, sandwich
from coeff import modes
ctx.prec=192

def run():
    P=2*A.pi()
    U=5/P**2
    h=A(2).sqrt()/3
    D=A(2)/3
    K=3*A(2).log()/4
    # On this path x=y=-t, a=b=2c=2h. Group by k-i-j, and add pure axis.
    N=54
    w=[A(0)]*(2*N+1)
    w[0]=(P/12)*(3*h*D-5*h**3)+U*A(3).zeta()
    for i,j,k,m,c in modes(N):
        L=P*h*(2*(i+j)+k)
        w[i+j-k]+=c*(-L).exp()*(m*D+U*(1+L))
    for k in range(1,N+1):
        L=P*h*k
        w[k]+=(-L).exp()*(k*k*D-U*(1+L))/k**3
    # Use the stronger local-cube decay rate of Sec. VII. The Hessian
    # tail majorant dominates each value term too. Divide by D at the end.
    q=(-A('1.55')).exp()
    tail=A(2)**21*55**8*q**55/(1-q*Q(56,55)**8)/D
    assert tail<Q(1,10**15)
    rows=[]
    for j in range(181):
        t=Q(j,360)
        z=sum(b*(P*t*k).cos() for k,b in enumerate(w))/D
        if j==120:
            assert abs(z-K)<tail
        else:
            assert z-tail>K
        rows.append({'j':j,'t':str(t),**sandwich('phi',z-tail,z+tail,14),
                     **sandwich('excess',z-K-tail,z-K+tail,14)})
    emit("slice",rows)
    print("Illustrative phase profile",rows[0],rows[120],rows[-1])

if __name__=='__main__':
    run()
