"""Strict convexity on a cube about a reduced representative of Bolza.
Enclose the cubic Taylor polynomial via 64 matrices; bound all higher
Hessian terms by the absolute Taylor remainder, without sampling directions.
"""
from itertools import product,combinations_with_replacement as multis
from tables import Ball as A, Q, BASE, pair, emit, record, ctx
from coeff import modes
import json
ctx.prec=192
pi=A.pi()
P=2*pi
u=5/P**2
p=pi/6
m3=[[0,1,0],[1,0,0],[0,0,-2]]
eta=[1,1,-1]
h=A(2).sqrt()/3
a=2*h
Y=[a,a,h]
X=[Q(-1,3),Q(-1,3),Q(1,3)]
D=A(2)/3
r=[a,a,-a]
R=A(1)/1000
d=R*(sum(map(abs,r))+2*R)
rm=[R,R,2*R]
K=3*A(2).log()/4
N=24
shells=list(modes(N))+[(0,0,j,-j*j,-Q(1,j**3)) for j in range(1,N+1)]
keys=[q for j in range(4) for q in multis(range(6),j)]
pairs=[q for q in keys if len(q)==2]
def C(w):
    return [A(1),-A(1)/2,-A(1)/2][w%3]
def S(w):
    return [A(0),A(3).sqrt()/2,-A(3).sqrt()/2][w%3]
def poly():
    z={q:A(0) for q in keys}
    L=p*(2*a-h)-K
    z[()]=L*D-5*p*h**3+u*A(3).zeta()
    for i in range(3):
        z[i,]=L*r[i]+D*p*eta[i]-5*p*(h**2 if i<2 else -h**2)
        for j in range(i,3):
            U=0 if i==j!=2 else (h if j<2 else (-2*h if i==2 else a-2*h))
            z[i,j]=L*m3[i][j]+p*(eta[i]*r[j]+eta[j]*r[i])-5*p*U
            for k in range(j,3):
                term=1 if i<j<k else (-2 if i!=2 and j==2 else 6 if i==2 else 0)
                z[i,j,k]=p*(eta[k]*m3[i][j]+eta[j]*m3[i][k]+eta[i]*m3[j][k])-5*p*term
    return z

def beta():
    # H entry errors of degree >=2 in the displacement. Derivative of order
    # q in Y changes B to B-q*u before product derivatives of D.
    rem={ij:A(0) for ij in pairs}
    z=poly()
    for i,j,k,m,c in shells:
        v=[P*i,P*j,P*k]
        w=v[0]*a+v[1]*a+v[2]*h
        arg=k-i-j
        ce=c*(-w).exp()
        g=[C(arg),-S(arg),-C(arg),S(arg)]
        B=m*D+u*(1+w)
        pd={}
        for q in keys:
            ny=sum(x<3 for x in q)
            key=tuple(sorted(x%3 for x in q))
            if key not in pd:
                pd[key]=A(1) if not key else pd[key[:-1]]*v[key[-1]]
            F=(-1)**ny*pd[key]*(B-ny*u)
            for l,ind in enumerate(q):
                if ind>=3: break
                rest=q[:l]+q[l+1:]
                F+=(-1)**(ny-1)*r[ind]*m*pd[tuple(sorted(x%3 for x in rest))]
                for t in range(l+1,len(q)):
                    jnd=q[t]
                    if jnd>=3: break
                    V=1 if len(q)==2 else v[q[3-l-t]%3]
                    F+=(-1)**(ny-2)*m3[ind][jnd]*m*V
            z[q]+=ce*g[len(q)-ny]*F
        # Absolute Taylor majorant using a complex phase. |delta log|<=2f.
        av=list(map(abs,v))*2
        f=R*sum(av[:3])
        mult=abs(ce)*(2*f).exp()
        rr=[abs(t) for t in r]+[0]*3
        dr=rm+[0]*3
        for i,j in pairs:
            n=int(i<3)+int(j<3)
            M=abs(m3[i][j]) if n==2 else 0
            B0=av[i]*av[j]*abs(B-n*u)+abs(m)*(av[i]*rr[j]+av[j]*rr[i]+M)
            B1=av[i]*av[j]*(abs(m)*R*sum(rr)+u*f)+abs(m)*(av[i]*dr[j]+av[j]*dr[i])
            B2=av[i]*av[j]*abs(m)*2*R*R
            rem[i,j]+=mult*(2*f*f*B0+2*f*B1+B2)
    return z,rem
def pivots(mat):
    out=[]
    for i in range(6):
        t=mat[i][i]
        assert t>0, (i,t)
        out.append(t)
        for j in range(i+1,6):
            for k in range(i+1,6):
                mat[j][k]-=mat[i][k]*mat[j][i]/t
    return out
def main():
    z,loss=beta()
    # The omitted modes are bounded on the entire cube, including Hessians.
    lossmax=max(sum(loss[tuple(sorted((i,j)))] for i in range(6)) for j in range(6))
    assert lossmax<A('0.018')
    assert abs(z[()])<Q(1,10**16) and all(abs(z[i,])<Q(1,10**15) for i in range(6))
    tails=A(0)
    for i,j,k,m,c in modes(54):
        n=i+j
        if n<=N:continue
        lower=P*((a-R)*n+h*k-R*abs(k))
        b=abs(c)*(-lower).exp()*(abs(m)+u*(1+lower))
        tails+=b*256*n*n
    for j in range(N+1,55):
        tails+=A(256)*j*j*(-P*j*(h-R)).exp()*(1+u*(1+P*j))/j
    decay=(-A('1.55')).exp()
    tails+=2**21*55**8*decay**55/(1-decay*(A(56)/55)**8)
    assert tails<A('0.0001')
    assert P*(a-R)-pi*(1+4*(h+R)**2).sqrt()>A('1.55')
    data=[]
    for ss in product((-1,1),repeat=6):
        matrix=[[z[tuple(sorted((i,j)))]+sum(R*ss[k]*z[tuple(sorted((i,j,k)))]
                for k in range(6))-int(i==j)*A('0.05') for i in range(6)] for j in range(6)]
        ps=pivots(matrix)
        data.append({'signs':''.join('+' if x==1 else '-' for x in ss),
                       **{k:v for j,vv in enumerate(ps) for k,v in pair('pivot'+str(j+1),vv,13).items()}})
    emit("vertices",data)
    emit("derivatives",[{'multi_index':''.join(str(i+1) for i in q) or '0',
        **pair('finite',z[q],19)} for q in keys])
    emit("variation",[{'indices':str(i+1)+str(j+1),**pair("loss",loss[i,j],14)} for i,j in pairs])
    record("neighborhood",{'radius':'1/1000','coordinates':'a,b,c,x,y,t',
        'finite_order':N,'psd_margin':'1/20','finite_row_loss_lt':'0.018',
        'tail_per_entry_lt':'0.0001','lower_hessian':'0.03',
        'matrices':len(data),'constant_reference':'Pioline(77), symplectic image'})
    print('Reduced Hessian. Positive on 64 vertices with full-cube remainder.')
if __name__=='__main__':
    main()
