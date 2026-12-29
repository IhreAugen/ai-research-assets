"""Read the exported generators. Recover stationary fluxes, then sum via a
symmetric tilted walk, with no forward/reverse probability arrays. All input
fractions are exact endpoints. This module does not import the generators.
"""
from fractions import Fraction as Q
from collections import defaultdict
from flint import arb as A,ctx
import csv,json
ctx.prec=448

def a(s):
    return A(str(s))

def interval(p):
    lo,hi=map(Q,p)
    assert lo<=hi and hi-lo<Q('1e-45')
    return a(lo).union(a(hi))

def check(y,l,u):
    assert a(l)<y<a(u), (str(y),l,u)

def bracket(p,g):
    l,h=map(Q,p)
    assert l<h and h-l<Q('1e-54')
    assert g(a(l))<0<g(a(h))
    for _ in range(92):
        y=(l+h)/2
        if g(a(y))>0:
            h=y
        else:
            assert g(a(y))<0
            l=y
    return a(l).union(a(h))

def read_spec(d):
    name=d['model']
    x=Q(d['x'])
    gold='z' in d
    m=2*A(1).tanh()
    if gold:
        if name=='bridge':
            z=bracket(d['z'],lambda z:z**2*(2*z+9)-3)
            check(z,'0.5452602553351021418','0.5452602553351021419')
        else:
            z=bracket(d['z'],lambda z:((((5*z+45)*z+86)*z+86)*z+69)*z-35)
            check(z,'0.3251188458875475075','0.3251188458875475077')
        assert Q(d['scale'])==min(1,1/x)
        if name=='four':
            N=4
            p=(1-z)/2
            C=[(0,1,0,1-p),(0,2,1,p),(1,2,2,z),(1,3,1,p),(2,3,0,1-p),(3,0,3,A(1))]
            R=[-p/2,(1-p+z/(1-p))/2,-p/(1-p),A(0)]
        elif name=='bridge':
            N=4
            C=[(0,1,0,A(1)),(1,2,1,z),(1,3,2,1-z),(2,3,1,z),(3,0,0,A(1))]
            R=[A(0),(z-1)/2,z]
        elif name=='split':
            N=4
            C=[(0,1,0,A(2)),(1,2,1,A(1)),(2,0,1,A(1)),(1,3,2,A(1)),(3,0,2,A(1))]
            R=[A(0),A(1)/4,-A(1)/4]
        else:
            k={'single':1,'five':2,'seven':3}[name]
            N=2*k+1
            C=[(i,(i+l+1)%N,l,A(1)) for i in range(N) for l in range(k)]
            R=[A(2*l+1)/k-1 for l in range(k)]
        s=(A(1).tanh()+1-A(1).tanh()**2)*a(min(x,1))/4
        t=[1+s*r for r in R]
        if name=='single':
            assert d['shift']==['0','0']
        else:
            def gap(u):
                return sum(w*(2*(t[l]+u)-m/(t[l]+u).tanh()) for i,j,l,w in C)
            u=bracket(d['shift'],gap)
            t=[y+u for y in t]
        eta=3*sum(w*R[l]**2 for i,j,l,w in C)/sum(w for i,j,l,w in C)
        assert interval(d['eta']).overlaps(eta)
        if name=='four':
            check(eta,'0.31257734732212246620','0.31257734732212246621')
        L=Q(1)
        if name=='bridge':
            check(eta,'0.16211064278354647319','0.16211064278354647320')
    else:
        assert x==4
        P=[a(Q(s)) for s in d['parameters'].split()]
        L=Q(d['scale'])
        assert L==(Q('1.05') if name=='variable4' else 1)
        eta=None
        N=4
        if name=='split4':
            u,b,c=P
            C=[(0,1,0,A(1)),(1,2,1,u),(2,0,1,u),(1,3,2,1-u),(3,0,2,1-u)]
            t=[A(1),b,c]
        elif name in ('ring5','ring7','original5'):
            N=int(name[-1])
            k=N//2
            if name=='original5':
                t=P
                assert list(map(Q,d['parameters'].split()))==[Q(4,5),Q(6,5)]
                lo=2*t[0]*t[0].tanh()
                hi=2*t[1]*t[1].tanh()
                weights=[(hi-m)*t[0].tanh(),(m-lo)*t[1].tanh()]
            else:
                t=P[k-1:]+[A(1)]
                weights=P[:k-1]+[A(1)]
            C=[(i,(i+l+1)%N,l,weights[l]) for i in range(N) for l in range(k)]
        else:
            if name=='symmetric4':
                z=P[0]
                p=r=(1-z)/2
                t=P[1:]+[A(1)]
                C=[(0,1,0,1-p),(0,2,1,p),(1,2,2,z),(1,3,1,r),(2,3,0,1-r),(3,0,3,A(1))]
            else:
                p,r=P[:2]
                t=P[2:7]+[A(1)]
                C=[(0,1,0,1-p),(0,2,1,p),(1,2,2,1-r-p),(1,3,3,r),(2,3,4,1-r),(3,0,5,A(1))]
        if name=='original5':
            assert d['alpha']==['1','1']
        else:
            def score(c):
                return sum(w*(2*t[l]*c-m/(t[l]*c).tanh()) for i,j,l,w in C)
            u=bracket(d['alpha'],score)
            t=[y*u for y in t]
    assert all(y>0 for y in t)
    assert len(t)==len(d['half_scores'])
    for y,z in zip(t,d['half_scores']):
        assert interval(z).overlaps(y)
    kappa=sum(w/t[l].tanh() for i,j,l,w in C)
    assert all(w>0 for i,j,l,w in C)
    assert len(C)==len(d['rates'])==len({tuple(sorted((i,j))) for i,j,_,_ in C})
    fac=P[7:]+[A(1)] if name=='variable4' else [A(1)]*N
    marg=[fac[i]*sum(w/t[l].tanh() for u,v,l,w in C if i in (u,v)) for i in range(N)]
    mu=list(map(interval,d['mass']))
    assert len(mu)==N and min(mu)>0 and sum(mu).contains(1)
    assert all(v.overlaps(y/sum(marg)) for v,y in zip(mu,marg))
    exit=[A(0) for i in mu]
    enter=exit[:]
    adj=[[] for i in mu]
    ent=A(0)
    for obj,(i,j,l,w) in zip(d['rates'],C):
        assert (obj['src'],obj['dst'],obj['level'])==(i,j,l)
        f,g=map(interval,[obj['k_forward'],obj['k_reverse']])
        assert min(f,g)>0
        u,v=f*mu[i],g*mu[j]
        assert (u-v).overlaps(w/kappa)
        assert ((u/v).log()/2).overlaps(t[l])
        ent+=(u-v)*(u/v).log()
        exit[i]+=u
        exit[j]+=v
        enter[i]+=v
        enter[j]+=u
        h=(f*g).sqrt()/a(L)
        adj[i].append((j,l,1,h))
        adj[j].append((i,l,-1,h))
    assert sum(exit).contains(1) and ent.overlaps(m)
    for i in range(N):
        assert exit[i].overlaps(enter[i])
        if L==1:
            assert exit[i].overlaps(mu[i])
        else:
            stay=1-exit[i]/mu[i]/a(L)
            assert 0<stay<1
            adj[i].append((i,0,0,stay))
    return mu,adj,t,L,eta

def direct(d,rows,tab):
    mu,adj,t,L,eta=read_spec(d)
    # Tilt by sqrt(mu), keeping the endpoint even for a circulant.
    start=[v.sqrt() for v in mu]
    z=(0,)*len(t)
    vec={(i,z):s for i,s in enumerate(start)}
    y=a(Q(d['x'])*L)
    J=d['last_count']
    assert J==int(tab['last'])==len(rows)-1
    if eta is None:
        assert len(mu)==int(tab['sites']) and len(d['rates'])==int(tab['edges'])
        assert L==Q(tab['uniform_rate'])
    else:
        assert (tab['x'],tab['scale'])==(d['x'],d['scale'])
    val=A(0)
    term=(-y).exp()
    tail=1-term
    factors={}
    for j,row in enumerate(rows):
        assert (row['model'],row['x'],row['scale'],int(row['j']))==(d['model'],d['x'],d['scale'],j)
        merged=d['model'] in ('single','five','seven','ring5','ring7','original5')
        assert len(vec)==int(row['groups'])*(len(mu) if merged else 1)
        cond=A(0)
        for (i,c),v in vec.items():
            if c not in factors:
                factors[c]=(-abs(sum(u*r for u,r in zip(t,c)))).exp()
            cond+=v*start[i]*factors[c]
        check(cond,row['conditional_lo'],row['conditional_hi'])
        val+=term*cond
        if j==J:
            break
        nex=defaultdict(A)
        for (i,c),v in vec.items():
            for k,l,sign,w in adj[i]:
                h=list(c)
                h[l]+=sign
                nex[k,tuple(h)]+=w*v
        vec=nex
        term*=y/(j+1)
        tail-=term
    assert 0<tail<a(d['tail_upper'])<a('1e-19')*y**3
    # Keep the two endpoints separate to avoid radius rounding on large intervals.
    for low,high,mult in [('B_lo','B_hi',1),('error_percent_lo','error_percent_hi',50)]:
        assert a(tab[low])<mult*val and mult*(val+tail)<a(tab[high])
        assert Q(tab[high])-Q(tab[low])<Q('1e-15')
    return val,val+tail,eta

def table(p):
    with open(p+'.csv',encoding='utf8',newline='') as f:
        return list(csv.DictReader(f))

def read(p):
    with open(p+'.json',encoding='utf8') as f:
        raw=json.load(f)
    assert raw['bits']==336 and raw['m']=='2 tanh(1)' and raw['v']==1
    return raw['cases']

def test_set(files):
    records=read(files[0])
    bycount=table(files[1])
    vals=table(files[2])
    assert len(vals)==len(records)
    k=0
    results={}
    for d,tab in zip(records,vals):
        model=d['model']
        assert model==tab['model']
        x=Q(d['x'])
        end=k+d['last_count']+1
        lo,hi,eta=direct(d,bycount[k:end],tab)
        assert (model,x) not in results
        results[model,x]=lo,hi
        k=end
        if eta is not None:
            if model=='single':
                g=h=A(0)
            else:
                g=results['single',x][0]-hi
                h=results['single',x][1]-lo
            den=a(x)**3*(1-A(1).tanh()**2)*(A(1).tanh()+1-A(1).tanh()**2)/48
            assert a(tab['gain_lo'])<g and h<a(tab['gain_hi'])
            check(eta,tab['limit_lo'],tab['limit_hi'])
            assert a(tab['ratio_lo'])<g/den and h/den<a(tab['ratio_hi'])
        else:
            print(model,tab['error_percent_lo'],tab['error_percent_hi'],flush=True)
    assert k==len(bycount)
    return results,k

def main():
    c,n=test_set(('designs','counts','movies'))
    w,l=test_set(('challenge','uniformized','networks'))
    assert (n,l,len(c),len(w))==(1107,288,76,9)
    steps=[Q(1,2**j) for j in range(11)]+[Q(2),Q(4)]
    assert set(c)=={(s,x) for s in ['single','split','bridge','four','five','seven'] for x in steps
                    if x<=1 or s!='seven'}
    all4={s:v for (s,x),v in list(c.items())+list(w.items()) if x==4}
    order=['single','split','split4','bridge','four','other4','symmetric4','frozen4','equal4',
           'variable4','original5','five','ring5','ring7']
    assert set(all4)==set(order)
    for left,right in zip(order,order[1:]):
        assert all4[left][0]>all4[right][1]
    out=dict(bits=ctx.prec,main_cases=len(c),separate_cases=len(w),
             main_count_rows=n,uniformized_rows=l,descending_error_at_4=order)
    with open('recheck.json','w',encoding='utf8',newline='\n') as f:
        json.dump(out,f,indent=1)
        f.write('\n')
    print('Tilted walk checks',n+l,'count rows,',len(c)+len(w),'models and times')
if __name__=='__main__':
    main()
