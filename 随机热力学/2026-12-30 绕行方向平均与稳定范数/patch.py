"""Analytic stress checks of the transport estimate in a flat chart.
No local polynomial probe is a global solution of the surface problem.
"""
from tables import Q, Ball as A, record, emit, pair
from math import comb
def moment(n,m):
    # Normalized patch mass. Integral over 1<=x<=2, -1<=y<=1.
    if m%2:return Q(0)
    x=sum(Q(comb(n,i)*2,(i+3)*(i+4)*(i+5)) for i in range(n+1))
    y=Q(16,(m+1)*(m+3)*(m+5))
    return Q(225,8)*x*y
def powers(p,q):
    data={}
    for (i,j),x in p.items():
        for (k,l),y in q.items():
            key=i+k,j+l
            data[key]=data.get(key,0)+x*y
    return data
def test(V,ratio,case):
    L=V*ratio**2
    s=ratio
    f={(0,0):Q(2),(1,0):Q(1,2),(1,1):Q(case,5),(0,2):Q(3,7),(2,1):Q(1,3)}
    dx={(i-1,j):i*x for (i,j),x in f.items() if i}
    dy={(i,j-1):j*x for (i,j),x in f.items() if j}
    rho=powers(f,f)
    d=Q(2,3);v=V*Q(5,4)
    def av(data):
        return sum(x*moment(i,j)*L**i*s**j for (i,j),x in data.items())
    # Div-free physical current (F1+v*d*f^2,F2); choose F1=0 and integrate in y.
    F2={(i-1,j+1):-v*d*i*x/(j+1) for (i,j),x in rho.items() if i}
    F2.update({(0,0):Q(1,9)})
    deriv=av({(i,j):(2*i+j)*x for (i,j),x in rho.items()})
    trans=av({(i,j):j*x for (i,j),x in rho.items()})
    # Direct integral of 2x (d_y patch) F2/(v d), independent of moment derivative.
    def du(i,j):
        if j%2==0:return Q(0)
        return Q(-16,(j+2)*(j+4))*Q(15,16)*moment(i,0)
    adv=sum(2*x*du(i+1,j)*L**(i+1)*s**(j-1) for (i,j),x in F2.items())/(v*d)
    assert deriv==trans+adv and av(rho)>0
    def integrate(poly):
        return sum(x*(2**(i+1)-1)*L**(i+1)*2*s**(j+1)/((i+1)*(j+1))
                   for (i,j),x in poly.items() if j%2==0)
    # f>=1 throughout the chart. Replacing 1/f² by 1 is an upper bound on cost.
    assert Q(1,V)<=s<=L<=Q(1,32) and abs(case)<=4
    lower=2-Q(abs(case),5)*2*L*s-4*L*L*s/3
    assert lower>1
    E=integrate(powers(dx,dx))+integrate(powers(dy,dy))
    J=integrate(powers(F2,F2))
    assert 0<=trans**2<=4*av(rho)*4*s*E/L
    assert 0<=adv**2<=4*av(rho)*(26/(v*d))**2*L*J/s**3
    return {'V':V,'s':str(s),'length':str(L),'test':case,
        'moment':str(av(rho)),'derivative':str(deriv),'transverse':str(trans),
        'by_parts':str(adv),'energy':str(E),'unweighted_residual':str(J)}
def run():
    assert moment(0,0)==1 and moment(1,0)==Q(3,2)
    rows=[]
    for power in range(6,25,2):
        V=2**power
        for shift in range((power-5)//2+1):
            for case in (-4,0,3):
                rows.append(test(V,Q(2**shift,V),case))
    emit("patch",rows)
    out=[]
    for shift in range(0,29):
        V=2**(6+2*shift)
        L=Q(1,64)
        s=Q(1,64*2**shift)
        assert V*s*s==L
        out.append({'V':V,'L':str(L),'s':str(s),
          **pair('slope',A(Q(1,2**shift)).sqrt(),15),
          **pair('integrated',2*(1-A(Q(1,2**shift)).sqrt()),15),
          **pair('radial_loss',(A(V)/64).log().sqrt(),15)})
    emit('transport',out)
    print(len(rows),'polynomial identities,',len(out),'transport scales')
if __name__=='__main__':
    run()
