"""Design perturbations and rigorously sum the stationary paths at fixed duration.

Traffic and duration refer to the original item 16: total rate one at every
site for these examples, x is the mean number of jumps, m=2*tanh(1).
"""
from fractions import Fraction as Q
from flint import arb as A,ctx
import csv,json
ctx.prec=336

def ag(q):
    return A(str(q))

def frac(x):
    return str(x.lower().fmpq()),str(x.upper().fmpq())

def decimal(q,n):
    y=int(q*10**n)
    return ('-' if y<0 else '')+str(abs(y)//10**n)+'.'+str(abs(y)%10**n).zfill(n)

def fmt(x,n=25):
    scale=10**n
    a=Q((Q(str(x.lower().fmpq()))*scale)//1-1,scale)
    b=Q(-((-Q(str(x.upper().fmpq()))*scale)//1)+1,scale)
    assert ag(a)<x<ag(b)
    return decimal(a,n),decimal(b,n)

def root(f,left,right,n=192):
    left,right=Q(left),Q(right)
    assert f(ag(left))<0<f(ag(right))
    for j in range(n):
        mid=(left+right)/2
        val=f(ag(mid))
        if val<0:
            left=mid
        elif val>0:
            right=mid
        else:
            raise ValueError('unresolved sign')
    assert f(ag(left))<0<f(ag(right))
    return ag(left).union(ag(right)),[str(left),str(right)]

def quintic(u):
    return 5*u**5+45*u**4+86*u**3+86*u**2+69*u-35

def cubic(u):
    return 2*u**3+9*u**2-3

def design(name):
    z,zbox=root(quintic,0,1,224)
    p=(1-z)/2
    if name=='single':
        return 3,[(i,(i+1)%3,A(1)/3,0) for i in range(3)],[A(0)],A(0),zbox
    if name=='four':
        edges=[(0,1,1-p,0),(0,2,p,1),(1,2,z,2),(1,3,p,1),(2,3,1-p,0),(3,0,A(1),3)]
        ranks=[-p/2,(1-p+z/(1-p))/2,-p/(1-p),A(0)]
        score=3*(1-z)*(5*z**3+11*z**2+15*z+1)/(8*(1+z)**2*(3+z))
        return 4,[(i,j,w/(3+z),l) for i,j,w,l in edges],ranks,score,zbox
    if name=='bridge':
        z,zbox=root(cubic,0,1,224)
        edges=[(0,1,A(1),0),(1,2,z,1),(1,3,1-z,2),(2,3,z,1),(3,0,A(1),0)]
        score=3*z*(1-z**2)/(2*(3+z))
        return 4,[(i,j,w/(3+z),l) for i,j,w,l in edges],[A(0),-(1-z)/2,z],score,zbox
    if name=='split':
        edges=[(0,1,A(1)/3,0),(1,2,A(1)/6,1),(2,0,A(1)/6,1),
               (1,3,A(1)/6,2),(3,0,A(1)/6,2)]
        return 4,edges,[A(0),A(1)/4,-A(1)/4],A(1)/8,zbox
    k={'five':2,'seven':3}[name]
    N=2*k+1
    edges=[(i,(i+l+1)%N,A(1)/(k*N),l) for i in range(N) for l in range(k)]
    ranks=[A(2*l+1-k)/k for l in range(k)]
    return N,edges,ranks,1-A(1)/(k*k),zbox

def build(name,xq,step):
    N,edges,R,eta,zbox=design(name)
    assert sum(w for _,_,w,l in edges).contains(1)
    assert sum(w*R[l] for _,_,w,l in edges).contains(0)
    assert (3*sum(w*R[l]**2 for _,_,w,l in edges)-eta).contains(0)
    h=A(1)
    m=2*h.tanh()
    d=h.tanh()+1/h.cosh()**2
    C=d/(48*h.cosh()**2)
    x=ag(xq)
    eps=x*d*ag(step)/4
    def res(c):
        return 2*(1+c)-m*sum(w/(1+c+eps*R[l]).tanh() for i,j,w,l in edges)
    if name=='single':
        shift=A(0)
        sbox=['0','0']
    else:
        assert max(abs(eps*q) for q in R)<ag('3/4')
        shift,sbox=root(res,0,1)
    t=[1+shift+eps*r for r in R]
    H=sum(w/t[l].tanh() for i,j,w,l in edges)
    mu=[A(0) for _ in range(N)]
    flows=[]
    for i,j,a,l in edges:
        W=a/t[l].tanh()/H
        f=(W+a/H)/2
        g=(W-a/H)/2
        assert min(f,g)>0
        mu[i]+=W/2
        mu[j]+=W/2
        flows.append((i,j,l,f,g))
    assert sum(mu).contains(1)
    assert (sum((f-g)*(f/g).log() for i,j,l,f,g in flows)-m).contains(0)
    adj=[[] for _ in range(N)]
    rates=[]
    for i,j,l,f,g in flows:
        adj[i].append((j,l,1,f/mu[i],g/mu[i]))
        adj[j].append((i,l,-1,g/mu[j],f/mu[j]))
        rates.append(dict(src=i,dst=j,level=l,k_forward=frac(f/mu[i]),k_reverse=frac(g/mu[j])))
    for row in adj:
        assert sum(z[3] for z in row).contains(1) and sum(z[4] for z in row).contains(1)
    obj=dict(model=name,x=str(xq),scale=str(step),mass=list(map(frac,mu)),rates=rates,
             z=zbox,shift=sbox,half_scores=list(map(frac,t)),eta=frac(eta))
    return obj,adj,mu,t,C,eta

def limit(x):
    # Geometric upper bound on the omitted Poisson tail.
    j=0
    term=(-x).exp()
    while True:
        if (x/(j+2)<1 and term*x/(j+1)/(1-x/(j+2))<ag('1e-19')*x**3):
            return j,term*x/(j+1)/(1-x/(j+2))
        term*=x/(j+1)
        j+=1

def value(name,xq,step):
    return integrate(name,xq,step,build(name,xq,step))

def integrate(name,xq,step,setup,rate=Q(1)):
    saved,adj,mu,t,C,eta=setup
    x=ag(xq*rate)
    J,tail=limit(x)
    # Group by endpoint and signed counts for each distinct score.
    # Every path in a group has the same likelihood ratio, including ties.
    # Homogeneous circulants require no endpoint once each step type is recorded.
    small=name in ('single','five','seven','ring5','ring7','original5')
    if small:
        adj=[[(0,l,s,p,q) for j,l,s,p,q in adj[0]]]
        mu=[A(1)]
    counts=(0,)*len(t)
    now={(i,counts):(a,a) for i,a in enumerate(mu)}
    prob=(-x).exp()
    val=A(0)
    bycount=[]
    for j in range(J+1):
        assert sum(y[0] for y in now.values()).contains(1)
        assert sum(y[1] for y in now.values()).contains(1)
        e=sum(p.min(q) for p,q in now.values())
        assert e>0
        bycount.append(dict(model=name,x=str(xq),scale=str(step),j=j,groups=len(now),
                     conditional_lo=fmt(e)[0],conditional_hi=fmt(e)[1]))
        val+=prob*e
        if j==J:
            break
        prob*=x/(j+1)
        nxt={}
        for (i,c),(p,q) in now.items():
            for k,l,d,f,g in adj[i]:
                new=c if d==0 else c[:l]+(c[l]+d,)+c[l+1:]
                key=(k,new)
                if key in nxt:
                    a,b=nxt[key]
                    nxt[key]=(a+p*f,b+q*g)
                else:
                    nxt[key]=(p*f,q*g)
        now=nxt
    B=val.union(val+tail)
    saved['last_count']=J
    saved['tail_upper']=str(tail.upper().fmpq())
    return B,saved,bycount,C,eta

def write(name,rows):
    with open(name+'.csv','w',encoding='utf8',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)

def run():
    all_inputs=[]
    values=[]
    paths=[]
    for x in [Q(1,2**k) for k in range(10,-1,-1)]+[Q(2),Q(4)]:
        for name in ('single','split','bridge','four','five','seven'):
            scale=Q(1) if x<=1 else Q(1,int(x))
            if x>1 and name=='seven':
                continue
            B,saved,bycount,C,eta=value(name,x,scale)
            if name=='single':
                base=B
            gain=base-B if name!='single' else A(0)
            ratio=gain/(C*ag(x)**3)
            rec=dict(x=str(x),model=name,scale=str(scale),last=saved['last_count'])
            for k,v in [('B',B),('gain',gain),('error_percent',50*B),('ratio',ratio),('limit',eta)]:
                rec[k+'_lo'],rec[k+'_hi']=fmt(v,21)
            assert rec['ratio_lo']!=rec['ratio_hi']
            values.append(rec)
            paths.extend(bycount)
            all_inputs.append(saved)
            if x in (Q(1,1024),Q(1,4),Q(1),Q(4)):
                print(x,name,saved['last_count'],float(B)*50,float(ratio),float(gain))
    write('movies',values)
    write('counts',paths)
    with open('designs.json','w',encoding='utf8',newline='\n') as f:
        json.dump({'bits':ctx.prec,'v':1,'m':'2 tanh(1)','cases':all_inputs},f,indent=1)
        f.write('\n')
    print('certified',len(values),'cases',len(paths),'count rows')
if __name__=='__main__':
    run()
