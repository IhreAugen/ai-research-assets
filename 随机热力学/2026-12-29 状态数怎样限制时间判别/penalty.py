"""Finite-size lower bounds for x=4. Reconstruct the witness on its support.

No dynamic-programming comparison depends on a floating-point argmax.
The Arb maxima enclose the best projection gains with all signs and knots.
"""
from fractions import Fraction as Q
from flint import arb as A,ctx
from designs import ag,fmt,write
from recheck import table
import json
ctx.prec=248
def witness(data):
    I=[int(r['index']) for r in data]
    assert I==list(range(3073))
    s=[i for i in I if Q(data[i]['raw'])>0]
    assert s==list(range(684,1259))
    t=[A(i)/1024 for i in s]
    r=[ag(Q(data[i]['raw'])) for i in s]
    m=2*A(1).tanh()
    costs=[2*y*y.tanh() for y in t]
    # Solve for the two unknown endpoint weights anew.
    m0=1-sum(r[1:-1])
    m1=m-sum(w*h for w,h in zip(r[1:-1],costs[1:-1]))
    r[0]=(costs[-1]*m0-m1)/(costs[-1]-costs[0])
    r[-1]=m0-r[0]
    assert min(r)>0
    for j,u in zip(s,r):
        assert ag(data[j]['mass_lo'])<u<ag(data[j]['mass_hi'])
    return [A(0)]+t,[A(0)]+[p/y.cosh()/2 for y,p in zip(t,r)]
def projection(t,p,cap):
    n=len(t)
    # At each candidate record the correlation against one half measure.
    dist=[(-A(j)/1024).exp() for j in range(1259)]
    nodes=[0]+list(range(684,1259))
    W=[sum(p[i]*dist[abs(u-v)] for i,u in enumerate(nodes)) for v in nodes]
    cost=sum(y*z for y,z in zip(p,W))-W[0]**2
    gain=[[] for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            rho=dist[nodes[j]-nodes[i]]
            growth=(W[j]-rho*W[i])**2/(1-rho*rho)
            assert growth>0
            gain[j].append(growth)
    assert all(t[j]==A(nodes[j])/1024 for j in range(n))
    best=[A(0)]+[A(-1)]*(n-1)
    err=[cost]
    for k in range(1,cap+1):
        row=[A(-1)]*n
        top=A(0)
        for j in range(k,n):
            b=A(0)
            for i in range(k-1,j):
                b=b.max(best[i]+gain[j][i])
            row[j]=b
            top=top.max(b)
        best=row
        err.append(cost-top)
        assert 0<err[-1]<err[-2]
    return err

def main():
    data=table('lattice')
    t,p=witness(data)
    with open('continuum.json',encoding='utf8') as f:
        ct=json.load(f)[-1]
    assert ct['N']==131072 and ct['endpoint']==3072
    x=A(4)
    A0=1+2*sum(p)
    c=(x*A0)**2/((x*A0).exp()-1-x*A0)
    factor=x*x*(-x*A0).exp()/(c+2*x)
    e=projection(t,p,24)
    half=[]
    for j,r in enumerate(e):
        lo,hi=fmt(r,29)
        half.append(dict(knots=j,squared_error_lo=lo,squared_error_hi=hi))
    write('halfline',half)
    rows=[]
    for n in range(3,26):
        d=n-1
        E=2*e[0]
        for i in range(d+1):
            E=E.min(e[i]+e[d-i])
        interval=factor*E
        lo=ag(ct['B_lower'][0])+interval
        assert lo>ag(ct['B_feasible'][1])
        lower=fmt(50*lo,10)[0]
        assert lo*50>ag(lower)
        r=dict(N=n,d=d,local_sq_lo=fmt(E,25)[0],correction_lo=fmt(interval,25)[0],error_percent_lower=lower)
        rows.append(r)
        if n in (3,4,5,7,15,25):
            print(n,lower,flush=True)
    write('penalty',rows)
    with open('projection.json','w',encoding='utf8',newline='\n') as f:
        json.dump(dict(bits=ctx.prec,A=fmt(A0),c=fmt(c),factor=fmt(factor),
                       count=len(t)-1,max_incident=24),f,indent=1)
        f.write('\n')
if __name__=='__main__':
    main()
