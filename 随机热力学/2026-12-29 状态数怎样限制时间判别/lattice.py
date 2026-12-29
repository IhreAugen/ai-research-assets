"""An independent enclosure of item 16's x=4, v=1 unrestricted value.

A small Newton calculation supplies a trial law only. Subsequent bounds use
Arb, mass and cost correction, an alias bound, and a continuum tangent.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import pi
import json,csv
import numpy as np
from scipy.fft import rfft,irfft
from scipy.linalg import solve
from flint import arb as A, acb as Z, ctx
from designs import ag,fmt

def propose():
    # Index interval suggested by the earlier grid. No previous weights are inputs.
    S=np.arange(684,1259,dtype=int)
    t=S/1024.
    h=2*t*np.tanh(t)
    m=2*np.tanh(1.)
    s=1/np.cosh(t)
    C=np.column_stack((np.ones_like(t),h-m))
    b=np.array([1.,0.])
    w=np.ones(len(t))/len(t)
    w+=C@np.linalg.solve(C.T@C,b-C.T@w)
    N=65536
    dt=1/1024.
    y=np.arange(N//2+1)*pi/N
    ker=-np.expm1(-2*dt)/(np.expm1(-dt)**2+4*np.exp(-dt)*np.sin(y)**2)
    for _ in range(7):
        a=np.zeros(N)
        a[S]=w*s
        K=irfft(np.exp(4*(rfft(a).real-1))*ker,n=N)
        grad=K[S]*s
        Hess=2*(K[S[:,None]+S[None,:]]+K[abs(S[:,None]-S[None,:])])*np.outer(s,s)
        mat=np.block([[Hess,C],[C.T,np.zeros((2,2))]])
        sol=solve(mat,np.r_[-grad,b-C.T@w],assume_a='sym')
        w+=sol[:-2]
    assert min(w)>0
    return [Q(round(z*10**13),10**13) for z in map(float,w)]

def fixed(w):
    g=ag('1/1024')
    S=list(range(684,1259))
    weights=[ag(j) for j in w]
    h=lambda t: 2*t*t.tanh()
    m=h(A(1))
    cost=[h(i*g) for i in S]
    r0=1-sum(weights)
    r1=m-sum(a*b for a,b in zip(cost,weights))
    u=(r1-r0*cost[0])/(cost[-1]-cost[0])
    weights[-1]+=u
    weights[0]+=r0-u
    assert min(weights)>0 and sum(weights).contains(1)
    assert (sum(a*b for a,b in zip(cost,weights))-m).contains(0)
    return g,S,weights,cost,m

def alias(N,g,n,index):
    # Original signed traffic in the tilted law has total <=1. Its Poisson
    # remainder is bounded by the corresponding unweighted probability.
    assert N>n*1258+index
    j=A(-4).exp()
    for k in range(1,n+2):
        j*=A(4)/k
    tail=j/(1-A(4)/(n+2))
    r=(-N*g).exp()
    bound=2*(-(N-n*1258-index)*g).exp()/(1-r)+tail*(1+r)/(1-r)
    return bound

def enclose(w,N,save=False):
    ctx.prec=196
    g,S,weights,cost,m=fixed(w)
    arr=[A(0)]*N
    for j,r in zip(S,weights):
        arr[j]=arr[-j]=r/(j*g).cosh()/2
    phase=Z.dft(arr)
    cosh=g.cosh();sinh=g.sinh()
    vals=[]
    for j in range(N//2+1):
        assert phase[j].imag.contains(0)
        ker=sinh/(cosh-(A(2)*j/N).cos_pi())
        vals.append((4*(phase[j].real-1)).exp()*ker)
    res=Z.dft(vals+vals[-2:0:-1],inverse=True)
    end=3*1024
    a=alias(N,g,30,end)
    assert a<ag('1e-12')
    def coeff(j):
        assert res[j].imag.contains(0)
        return res[j].real+ag('0').union(-a)
    B=coeff(0)
    grad=[coeff(j)/(j*g).cosh() for j in range(end+1)]
    lam=(grad[S[0]]-grad[S[-1]])/(cost[-1]-cost[0])
    lam=ag(Q(round(Q(str(lam.mid().fmpq()))*10**13),10**13))
    assert lam>0
    mean=sum(grad[j]*p for p,j in zip(weights,S))
    penalties=[lam*(2*j*g*(j*g).tanh()-m) for j in range(end+1)]
    lower=penalties[-1]
    for j in range(end+1):
        lower=lower.min(grad[j]+penalties[j])
    loss=lam*g*g*(4*g).exp()/2
    lower-=loss
    gap=4*(mean-lower)
    assert 0<gap<ag('1e-6')
    # Convex tangent to B itself. The law was corrected to exact mass and mean.
    floor=B-gap
    assert 0<floor<B<1
    out={'N':N,'precision':ctx.prec,'width':'1/1024','endpoint':end,'cutoff':30,
         'alias':fmt(a,30),'tangent':fmt(lam),'cell_loss':fmt(loss),'gap':fmt(gap),
         'B_feasible':fmt(B),'B_lower':fmt(floor),
         'error_percent':[fmt(50*floor,10)[0],fmt(50*B,10)[1]]}
    if save:
        with open('lattice.csv','w',encoding='utf8',newline='') as f:
            data=csv.writer(f,lineterminator='\n')
            data.writerow(['index','raw','mass_lo','mass_hi','gradient_lo','gradient_hi'])
            for j in range(end+1):
                k=j-S[0]
                raw,mass=(w[k],weights[k]) if 0<=k<len(w) else (Q(0),A(0))
                data.writerow([j,str(raw),*fmt(mass,26),*fmt(grad[j],26)])
    return out

def main():
    w=propose()
    data=[enclose(w,N,save=(N==131072)) for N in (98304,131072)]
    a,b=data
    assert Q(a['B_feasible'][0])<=Q(b['B_feasible'][1]) and Q(b['B_feasible'][0])<=Q(a['B_feasible'][1])
    with open('continuum.json','w',encoding='utf8',newline='\n') as f:
        json.dump(data,f,indent=1)
        f.write('\n')
    print('Continuum enclosure for optimal error (%)',data[-1]['error_percent'])
    print('Alias bounds',a['alias'],b['alias'],'tangent gap',b['gap'])

if __name__=='__main__':
    main()
