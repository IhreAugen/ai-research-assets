"""Create the exact coefficients and rigorous uniform remainders for the search."""
from math import gcd
from tables import Ball as A,Q,BASE,ctx,emit
from bolza import coeffs

def modes(N):
    co=coeffs(N)
    for n in range(1,N+1):
        for i in range(n+1):
            j=n-i
            for h in range(-n,n+1):
                d=4*i*j-h*h
                g=gcd(i,j,h)
                if d< -g*g: continue
                c=sum(Q(co[d//r**2],r**3) for r in range(1,g+1) if g%r==0 and d>=-r*r)
                if c: yield (i,j,h,d,c)

def dyadic(a):
    n,d=abs(a).as_integer_ratio()
    e=1-d.bit_length()
    while n>=2**53:
        assert n%2==0
        n//=2
        e+=1
    assert 0<n<2**53 and d&(d-1)==0 and float(n)*2**e==abs(a)
    return str(n)+" "+str(e)

def gen(dest):
    ctx.prec=192
    P=2*A.pi()
    F=5/P**2
    T=Q(9,16)
    M=54
    N=16
    tail=[A(0)]*(M+1)
    dtail=[A(0)]*(M+1)
    raw=[]
    for i,j,h,d,c in modes(M):
        n=i+j
        v=P*A(3).sqrt()/2*(n+min(Q(h,2),0))
        b=abs(c)*(-v).exp()*(abs(d)+F/T*(1+v))
        tail[n]+=b
        dtail[n]+=b*(Q(9,4)*P*n+2)
        if n<=N:
            z=float(A(c))
            assert abs(A(c)-A(z))<A(abs(z))*2**-51
            raw.append('%d %d %d %d %d %s'%(i,j,h,d,1 if z>0 else -1,dyadic(z)))
    # For n>M bound each shell by 4096 n^6 exp(-1.28 n), see supplement.
    z=(-A('1.28')).exp()
    tau=4096*(M+1)**6*z**(M+1)/(1-z*(A(M+2)/(M+1))**6)
    dtau=4096*20*(M+1)**7*z**(M+1)/(1-z*(A(M+2)/(M+1))**7)
    off=[]
    ledger=[]
    for n in range(N+1):
        u=sum(tail[n+1:])+tau
        v=float(u)*(1+1e-13)
        assert A(v)>u
        w=sum(dtail[n+1:])+dtau
        y=float(w)*(1+1e-13)
        assert A(y)>w
        ledger.append(dict(order=n,value_tail=v.hex(),gradient_tail=y.hex()))
        off.append(dyadic(v)+' '+dyadic(y))
        if n in (0,3): assert v<(.331 if n==0 else .001581)
    emit('tails',ledger)
    print('interval coefficients',len(raw))
    dest.write_text(('%d %d\n'%(N,len(raw)))+'\n'.join(off+raw)+'\n',encoding='ascii',newline='\n')

if __name__=="__main__":
    from pathlib import Path
    gen(Path("modes.txt"))
