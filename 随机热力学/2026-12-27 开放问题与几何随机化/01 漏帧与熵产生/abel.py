"""Triangular system for the asymptotic corrector of G(1-t)."""
from fractions import Fraction as F
import math
def coeffs(N=16):
    fac=math.factorial
    u=[F((-1)**j,fac(j+1)) for j in range(N+2)] # v/t
    def mul(x,y): return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(N+2)]
    h=[F(0) for _ in range(N+2)]
    for i in range(1,N+2):
        h[i]=u[i]-F(1,i)*sum(j*h[j]*u[i-j] for j in range(1,i))
    r=[2*a for a in h]
    r[1]+=1
    a=[F(0)]
    p=[F(1)]+[F(0)]*(N+1)
    for k in range(1,N+1):
        p=mul(p,u)
        a.append(r[k+1]/p[1])
        for j in range(1,N+2-k):
            r[j+k]-=a[k]*p[j]
    assert not any(r)
    return a
if __name__=='__main__':
    a=coeffs()
    print([str(i) for i in a])
    print(list(map(float,a)))
