"""Fixed inputs at x=4. Each decimal is exact. No optimization call is used here."""
from fractions import Fraction as Q
from flint import arb as A,ctx
import json
from designs import ag,frac,fmt,root,integrate,write
ctx.prec=336
# Six-place proposals from search.py. Keep the unsuccessful basin as a control.
PARAMS={
    'original5': '0.8 1.2',
    'split4': '.565253 1.049747 .910096',
    'symmetric4': '.487040 1.033400 .725929 1.070181',
    'other4': '.375932 .367548 .959965 1.126734 .804877 1.157702 .948278',
    'equal4': '.279789 .239908 1.029365 .753278 1.071572 .698660 1.036810',
    'frozen4': '.276282 .247675 1.041039 .766157 1.093185 .710885 1.053759',
    'variable4': '.276282 .247675 1.041039 .766157 1.093185 .710885 1.053759 1.001173 1.022414 1.037027',
    'ring5': '.607958 .740110',
    'ring7': '.569303 .777440 .670921 .862480',
}

def setup(name):
    P=list(map(Q,PARAMS[name].split()))
    one=Q(1)
    m=2*A(1).tanh()
    rate=Q(21,20) if name=='variable4' else one
    if name=='split4':
        s,a,b=P
        N=4
        levels=[one,a,b]
        edges=[(0,1,one,0),(1,2,s,1),(2,0,s,1),(1,3,1-s,2),(3,0,1-s,2)]
    elif name in ('ring5','ring7','original5'):
        N=int(name[-1])
        k=N//2
        if name=='original5':
            levels=P
            # Rebuild the original example from its two strengths and exact cost.
            u,v=map(ag,P)
            p=(2*v*v.tanh()-m)/(2*v*v.tanh()-2*u*u.tanh())
            a=[p*u.tanh(),(1-p)*v.tanh()]
        else:
            a=P[:k-1]+[one]
            levels=P[k-1:]+[one]
        edges=[(i,(i+l+1)%N,a[l],l) for i in range(N) for l in range(k)]
    else:
        N=4
        if name=='symmetric4':
            z,b,c,d=P
            p=r=(1-z)/2
            levels=[b,c,d,one]
            indices=[0,1,2,1,0,3]
        else:
            p,r=P[:2]
            z=1-p-r
            levels=P[2:7]+[one]
            indices=list(range(6))
        E=[(0,1),(0,2),(1,2),(1,3),(2,3),(3,0)]
        edges=[(i,j,w,k) for (i,j),w,k in zip(E,[1-p,p,z,r,1-r,one],indices)]
    H=sum(a for i,j,a,l in edges)
    if name=='original5':
        circ=[(i,j,a/H,l) for i,j,a,l in edges]
        alpha=A(1)
        bracket=['1','1']
    else:
        circ=[(i,j,ag(a/H),l) for i,j,a,l in edges]
        def eq(c):
            return sum(a*(2*c*ag(levels[l])-m/(c*ag(levels[l])).tanh()) for i,j,a,l in circ)
        alpha,bracket=root(eq,Q(1,4),2)
    t=[alpha*ag(j) for j in levels]
    total=sum(a/t[l].tanh() for i,j,a,l in circ)
    out=[A(0) for _ in range(N)]
    flows=[]
    for i,j,a,l in circ:
        f=a/total*(1/t[l].tanh()+1)/2
        g=f-a/total
        assert f>g>0
        flows.append((i,j,l,f,g))
        out[i]+=f
        out[j]+=g
    mass=out[:]
    if name=='variable4':
        mass=[q*ag(k) for q,k in zip(out,P[7:]+[one])]
        den=sum(mass)
        mass=[q/den for q in mass]
    assert sum(out).contains(1) and sum(mass).contains(1)
    assert (sum((f-g)*(f/g).log() for i,j,l,f,g in flows)-m).contains(0)
    adj=[[] for _ in mass]
    rates=[]
    for i,j,l,f,g in flows:
        p=mass[i]*ag(rate)
        q=mass[j]*ag(rate)
        adj[i].append((j,l,1,f/p,g/p))
        adj[j].append((i,l,-1,g/q,f/q))
        rates.append(dict(src=i,dst=j,level=l,k_forward=frac(f/mass[i]),k_reverse=frac(g/mass[j])))
    if rate>1:
        for i,row in enumerate(adj):
            stay=1-out[i]/mass[i]/ag(rate)
            assert 0<stay<1
            row.append((i,0,0,stay,stay))
    for row in adj:
        assert sum(v[3] for v in row).contains(1) and sum(v[4] for v in row).contains(1)
    data=dict(model=name,x='4',scale=str(rate),parameters=PARAMS[name],alpha=bracket,
              mass=list(map(frac,mass)),rates=rates,half_scores=list(map(frac,t)))
    return (data,adj,mass,t,None,None),rate

def main():
    evidence=[]
    table=[]
    paths=[]
    for name in PARAMS:
        data,rate=setup(name)
        val,obj,bycount,_,_=integrate(name,Q(4),rate,data,rate)
        evidence.append(obj)
        paths+=bycount
        t=dict(model=name,sites=len(obj['mass']),edges=len(obj['rates']),uniform_rate=str(rate),last=obj['last_count'])
        t['B_lo'],t['B_hi']=fmt(val,21)
        t['error_percent_lo'],t['error_percent_hi']=fmt(50*val,17)
        table.append(t)
        print(name,t['error_percent_lo'],t['error_percent_hi'],bycount[-1]['groups'],flush=True)
    write('networks',table)
    write('uniformized',paths)
    with open('challenge.json','w',encoding='utf8',newline='\n') as f:
        json.dump(dict(bits=ctx.prec,v=1,m='2 tanh(1)',cases=evidence),f,indent=1)
        f.write('\n')
    print('direct designs',len(table),'rows by count',len(paths))

if __name__=='__main__':
    main()
