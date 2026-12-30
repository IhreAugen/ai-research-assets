"""Optional search for a comparison potential, independent of its verification."""
import csv
import sys
import numpy as np
from scipy.linalg import lstsq


def indices(degree):
    for d in range(degree+1):
        for k in range(d+1):
            for j in range((d-k)//2+1):
                i=d-k-j
                if j>1:continue
                yield i,j,k

def nodes(n):
    v=.5+.5*np.cos(np.arange(0,n+1)*np.pi/n)
    s,t=(a.ravel() for a in np.meshgrid(v,v))
    x,y,z=(s*np.sqrt(1+t*t),np.sqrt(1+s*s*t*t),np.sqrt(1+s*s))
    u=np.sqrt(1+s*s+s*s*t*t)
    return [np.vstack(c).T/u[:,None] for c in ((x,y,z),(z,x,y),(y,z,x))]

def laplace(ijk):
    i,j,k=ijk
    n=i+j+k
    for a,b,c in set([(i,j,k),(j,i,k)]):
        yield (a+1,b+1,c+1),(n+1)*(n+2)
        if a:yield (a-1,b+1,c+1),-a*(2*n-a+2)
        if b:yield (a+1,b-1,c+1),-b*(2*n-b+2)
        if c:yield (a+1,b+1,c-1),-c*(2*n-c)
        if a and b:yield (a-1,b-1,c+1),2*a*b
        if a and c:yield (a-1,b+1,c-1),2*a*c
        if b and c:yield (a+1,b-1,c-1),2*b*c

def matrix(n,deg,terms):
    x=np.vstack(nodes(n))
    p=[np.array([v**d for d in range(deg+2)]) for v in x.T]
    return np.stack([sum(a*p[0][i]*p[1][j]*p[2][k] for (i,j,k),a in laplace(ijk))
                     for ijk in terms],axis=1)

def find(deg,grid,rcond):
    terms=list(indices(deg))
    m=matrix(grid,deg,terms)
    c,_,rank,_=lstsq(m,np.ones(len(m)),cond=rcond,lapack_driver="gelsd")
    print(deg,grid,rcond,len(c),rank,max(abs(c)),max(abs(m@c-1)),flush=True,file=sys.stderr)
    return terms,c

if __name__=="__main__":
    # Keep the checked rational input intact when searching again.
    terms,c=find(12,23,2.e-14)
    if sys.argv[1:]==["--emit"]:
        out=csv.writer(sys.stdout,lineterminator="\n")
        out.writerow(["i","j","k","numerator","denominator"])
        for ijk,x in zip(terms,c):
            out.writerow([*ijk,round(x*10**18),10**18])
