"""Rank two plus diagonal resolvent. All variable arithmetic uses Arb balls."""
from functools import lru_cache
from math import comb
from flint import acb_mat,acb_series,ctx
from common import arb,acb,disc,exact,read

def diagonal(x,y):
    return acb_mat([[x,0],[0,y]])

I=diagonal(1,1)
def inflate(A,r):
    e=disc(r)
    return A+acb_mat([[e,e],[e,e]])

def norm(A):
    return max((abs(A[i,0])+abs(A[i,1])).upper() for i in (0,1))

@lru_cache(None)
def paths():
    def numbers(s):
        return tuple(map(int,s)) if s!='-' else ()
    data=[]
    for r in read("paths"):
        n=int(r['n'])
        v=exact(r['lo']).union(exact(r['hi']))
        data.append((n,int(r['left']),numbers(r['rest']),numbers(r['edges']),v))
    assert len(data)==564
    return data

def moments(a,k,R,om):
    # The unit variable x in each layer has probability density proportional
    # to exp[-1/(1-x^2)]. Incorporate the powers of a directly.
    W=R*om
    assert R<exact('0.014') and abs(W)<exact('0.030')
    assert ctx.cap==9
    v=acb_series([1,a])
    f=(v*(W*1j)).sin()/((v*R).sin()*(om*1j))
    g=f*f
    b=(W*1j)/(v*(W*1j)).tan()
    d=(b-b[0])/k
    assert min(t.prec for t in [f,g,d])>=9
    f,g,d=[[t[j] for j in range(9)] for t in [f,g,d]]
    m=[acb(0) for i in range(9)]
    l=[acb(0) for i in range(9)]
    for n,j,z,e,c in paths():
        prod=acb(c)
        for i in z: prod*=g[i]
        for i in e: prod*=d[i]
        m[n]+=g[j]*prod
        l[n]+=f[j]*prod
    # Total radial degree above eight. Each vertex coefficient <=1.01
    # and each edge has zero constant and higher coefficients <=1.01/k.
    for n in range(9):
        bound=(exact("1.01")**(2*n+1)*a**9*comb(9+n,2*n)/k**n)/(1-9*a)
        e=disc(bound)
        m[n]+=e
        l[n]+=e
    return b[0],m,l

def powers(L):
    out=[I,L]
    for j in range(7):
        out.append(out[-1]*L)
    return out

def dot(M,P):
    T=M[0]
    for i in range(1,9):
        T=T+M[i]*P[i]
    return T

def slow(tau,z):
    a=arb(1)/tau
    W=[1-a-(-arb(tau)/25).exp(),(-arb(tau)/25).exp()]
    v=acb_mat([[W[0].sqrt()],[W[1].sqrt()]])
    om=(2*a*z-1).sqrt()
    pi=arb.pi()
    h=om*pi
    u=h/h.tanh()
    t=a*h/h.sinh()*(W[0]*W[1]).sqrt()
    diag=[]
    m=[];l=[]
    for wi,k in zip(W,[exact("0.5"),exact("0.15")]):
        R=pi*k*a*wi
        b,mm,ll=moments(a,k,R,om)
        diag.append(b/k-a*wi*u)
        m.append(mm);l.append(ll)
    B=acb_mat([[diag[0],t],[t,diag[1]]])
    C=B.inv()
    M=[diagonal(x,y) for x,y in zip(*m)]
    J=[diagonal(x,y) for x,y in zip(*l)]
    # The infinity norm of B^{-1} controls the contraction.
    assert norm(C)<exact('0.59')
    L=C
    h0=exact("0.68")
    u0=7*a*h0
    tail=exact("1.01")*u0**9/(1-u0)
    # Ball calculation of a posteriori residual for the true limiting map.
    # Find the center with interval midpoints, then verify without reusing radii.
    for _ in range(11):
        H=dot(M,powers(L)).inv()*C
        L=acb_mat([[H[i,j].mid() for j in (0,1)] for i in (0,1)])
    assert norm(L)<h0
    R=inflate(dot(M,powers(L)),tail).inv()*C
    err=norm(R-L)/exact("0.88")
    L=inflate(L,err)
    P=powers(L)
    # Contributions of total graph degree >8. Each power transposed
    # has infinity norm at most twice the original.
    Y=inflate(dot(J,P),tail)
    Z=M[0]
    for n in range(1,9):
        for i in range(n+1):
            Z=Z+P[i].transpose()*M[n]*P[n-i]
    Z=inflate(Z,2*tail*(10+u0/(1-u0)))
    assert norm(Z-I)<exact("0.3")
    w=Y.transpose()*v
    u=Z.inv()*w
    # Spectral projectors in factored form preserve a small residue.
    d=(L[0,0]-L[1,1])/2
    h=d*(1+L[0,1]*L[1,0]/d**2).sqrt()
    den=d+h
    r=L[0,1]/den
    s=L[1,0]/den
    nu=[L[1,1]+den,L[0,0]-den]
    A=[(w[0,0]+s*w[1,0])*(u[0,0]+r*u[1,0])/(1+r*s),
       (w[1,0]-r*w[0,0])*(u[1,0]-s*u[0,0])/(1+r*s)]
    assert abs(h)>exact("0.0001")
    assert all(q.real>0 and abs(q)<h0 for q in nu)
    coeff=[aa*(1+a*vv/z) for aa,vv in zip(A,nu)]
    assert sum(x.abs_upper() for x in coeff)<20
    return nu,coeff,err,norm(C),norm(Z-I),abs(h).lower()

if __name__=='__main__':
    ctx.prec=164;ctx.cap=9
    for T in (120,180,360,600):
        for q,t in [("0.26",0),("0.285",0),("0.285","0.03"),("0.285",1),("0.4",155)]:
            nu,coeff,e,C,dz,g=slow(T,acb(q,t))
            print(T,q,t,*(v.str(5) for v in [nu[0],nu[1],abs(coeff[1]),e,C,dz,g]))
