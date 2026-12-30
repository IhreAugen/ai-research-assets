"""Independent high-precision check of the least separated accepted boxes.

Uses the exact grouped rational coefficients, direct trigonometric arguments and
componentwise second derivatives. No binary64 recurrences for powers.
"""
from tables import Ball as A,BASE,Q,pair,emit,ctx
from coeff import modes
from math import floor
import csv
ctx.prec=216
p=2*A.pi()
U=5/p**2
K=3*A(2).log()/4+A(2)**(-24)
P=p/12
def read(f):
    with (BASE/(f+'.csv')).open(encoding='utf8') as src:
        return list(csv.DictReader(src))
def conv(t):
    return A(float.fromhex(t))
def qbound(sine,rad):
    return abs(sine).min(A(1)) if rad.is_zero() else (abs(sine)+rad).min(A(1))

def direct(example,tails):
    # Coordinates in order a,b,c,x,y,t. These binary64 numbers are dyadic.
    arr=[[conv(example[k+'_'+t]) for t in "abcxyt"] for k in ("lo","hi","center","rad")]
    lo,hi,z,r=arr
    assert all(l<=x<=u and x-l<s and u-x<s for l,u,x,s in zip(*arr))
    N=int(example['order'])
    rule=int(example['rule'])
    jx=int(example['index'])
    assert N in (3,5,7,9,11,13,16) and 1<=rule<=3
    assert jx in ((3,4,5) if rule==3 else (-1,))
    a,b,c=z[:3]
    D=a*b-c*c
    Dtop=hi[0]*hi[1]-lo[2]**2
    R1=b*r[0]+a*r[1]+2*c*r[2]
    R2=r[0]*r[1]+r[2]**2
    D1=[b,a,-2*c]
    D2=[[0,1,0],[1,0,0],[0,0,-2]]
    eta=[1,1,-1]
    # Derivatives of c(a-c)(b-c) evaluated directly.
    poly1=[c*(b-c),c*(a-c),a*b-2*(a+b)*c+3*c*c]
    poly2=[[0,c,b-2*c],[c,0,a-2*c],[b-2*c,a-2*c,-2*(a+b)+6*c]]
    L=P*(a+b-c)-K
    value=L*D-5*P*c*(a-c)*(b-c)+U*A(3).zeta()
    g=[L*D1[j]+P*D*eta[j]-5*P*poly1[j] for j in range(3)]+[A(0)]*3
    hess=[[A(0) for i in range(6)] for j in range(6)]
    for i in range(3):
        for j in range(3):
            core=L*D2[i][j]+P*(eta[i]*D1[j]+eta[j]*D1[i])-5*P*poly2[i][j]
            hess[i][j]=abs(core)+(16 if i==j==2 else 6)*sum(r[:3])
    J=min(32,max(8,1+floor(4/float.fromhex(example['lo_c']))))
    adjust=[r[1],r[0],2*r[2]]
    md=[abs(x)+y for x,y in zip(D1,adjust)]
    nums=list(modes(N))+[(0,0,k,-k*k,-Q(1,k**3)) for k in range(1,J+1)]
    for i,j,k,m,w in nums:
        f=[p*i,p*j,p*k]
        v=list(map(abs,f))
        Y=sum(z[l]*f[l] for l in range(3))
        X=sum(z[l+3]*f[l] for l in range(3))
        ry=sum(r[l]*v[l] for l in range(3))
        rx=sum(r[l+3]*v[l] for l in range(3))
        Ymin=p*(i*lo[0]+j*lo[1]+k*(lo[2] if k>=0 else hi[2]))
        B=m*D+U*(1+Y)
        sx,cx=X.sin(),X.cos()
        term=w*(-Y).exp()
        value+=term*cx*B
        for l in range(3):
            g[l]+=term*cx*(m*D1[l]-f[l]*(B-U))
            g[l+3]-=term*sx*B*f[l]
        bound=abs(w)*(-Ymin).exp()
        C=bound*qbound(cx,rx)
        S=bound*qbound(sx,rx)
        Rb=abs(m)*(R1+R2)+U*ry
        B0,B1,B2=[abs(B-l*U)+Rb for l in range(3)]
        for l in range(3):
            for n in range(3):
                hess[l][n]+=C*(B2*v[l]*v[n]+abs(m)*(abs(D2[l][n])+v[l]*md[n]+v[n]*md[l]))
                hess[l][n+3]+=S*v[n]*(v[l]*B1+abs(m)*md[l])
                hess[l+3][n]+=S*v[l]*(v[n]*B1+abs(m)*md[n])
                hess[l+3][n+3]+=C*v[l]*v[n]*B0
    linear=sum(x*abs(y) for x,y in zip(r,g))
    rows=[sum(x*y for x,y in zip(r,line)) for line in hess]
    quad=sum(x*y for x,y in zip(r,rows))/2
    q=(-p*lo[2]).exp()
    axis=(Dtop+1+7*hi[2])*q**(J+1)/((J+1)*(1-q))
    rem=Dtop*conv(tails[N]['value_tail'])+axis
    derr=conv(tails[N]['gradient_tail'])+axis*(7*(J+4)+10)
    if rule==1:
        gap=value-linear-quad-rem
    elif rule==2:
        assert D>R1+3*R2
        gap=value-quad-rem-sum(r)*derr
    else:
        gap=abs(g[jx])-rows[jx]-derr
    prev=conv(example['margin'])
    assert gap>0 and prev>0
    # Padded C margins are conservative to roundoff of the final subtraction.
    assert gap>prev*(1-A(2)**(-45))
    return {'order':N,'rule':rule,'axis_order':J,'count':int(example['count']),
            **pair('center',value,22),**pair('linear',linear,22),**pair('quadratic',quad,22),
            **pair('tail',rem,22),**pair('direct_gap',gap,22),**pair('binary_gap',prev,22)}
def run():
    ex=read('examples')
    tails=read('tails')
    out=[direct(d,tails) for d in ex]
    emit('rechecks',out)
    print(len(out),'tightest margins re-evaluated with direct Hessian bounds')
if __name__=='__main__':
    run()
