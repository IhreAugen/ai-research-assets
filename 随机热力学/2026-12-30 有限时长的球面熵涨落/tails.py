"""Finite frequencies, continuous shells. No shell data or estimated tails as inputs."""
import math
from common import arb,acb,Q,exact,fmt,ub,emit,ctx
from kernel import slow

TAUS=list(range(120,601,60))
POINTS=['left','middle','right']

def thresholds():
    return [exact('.03'),(exact('.7')-exact('.056').sqrt())**2,exact('.3844')]

def coeff(q,P,N,index):
    t=arb(index)/N
    w=q*P/N
    j=acb(0,2*arb.pi())
    m=1/(w+j*t).expm1()
    L=(1-t)*m-w/j*(m-1/w.expm1())
    return L,L+(1-t)

def mgf(tau,y,z):
    b=(1-z/tau).sqrt()
    return (1+1/b)/2*(2*tau*y*z/(1+b)).exp()

def tilt(tau,i):
    if i==0: return '0.41' if tau<200 else ('0.36' if tau<360 else '0.322')
    if i==1: return '0.277' if tau<300 else ('0.287' if tau<480 else '0.294')
    return '0.253' if tau<360 else '0.273'

def settings(t0,i,y):
    # All floors and choices of branch use exact rational input.
    s=Q(t0)
    tau=exact(s)
    q0=tilt(s,i)
    q=exact(q0)
    P=math.ceil([Q(64,100),Q(58,100),Q(45,100)][i]*s)+62
    if P>=s: P=math.floor(s)-1
    assert 1<q*P and P<tau and y*tau<P and q>exact('.25')
    b=tau/4
    tail=mgf(tau,y,b)*(-b*P).exp()
    cutoff=exact(['.20','.16','.10'][i])
    for bw in range(5,50):
        omega=2*arb.pi()*bw
        eps=omega/(2*tau)
        if eps>exact('.4'): eps=exact('.4')
        assert 0<eps<=arb(1)/2
        c=1+(omega*eps-q)/tau
        assert c>1
        ray=4*(2*tau*tau*y*(1-(c/(1+eps**2)).sqrt())).exp()
        edge=4*tau*((2*y-1)*tau**2+q*tau).exp()
        final=2*(q*P).exp()*tail
        high=1000*(ray+edge+final)
        if high<(-cutoff*tau-32).exp():
            return tau,q0,q,P,bw*P,bw,tail,ray,edge,final,high
    raise ArithmeticError('Insufficient bandwidth.')

FINE=2**340
TILE=128

def diagnostic(t0,i,y=None,bandwidth=4):
    if y is None: y=thresholds()[i]
    tau,q0,q,P,J,cutoff_bw,tail,ray,edge,final,high=settings(t0,i,y)
    assert bandwidth in (4,16)
    N=bandwidth*P
    assert J==cutoff_bw*P
    J=max(J,N)
    a=1/tau
    sums=[arb(0) for k in range(6)]
    worst=[arb(0) for k in range(3)]
    mingap=arb(1)
    weights=[arb(0),arb(0)]
    blocks=[]
    lists=sums[:]
    for j in range(J):
        z=acb(q,2*arb.pi()*j/P)
        assert abs(z)<200 and j<FINE
        nus,C,r,cb,dz,g=slow(tau,z)
        worst=[max(x,y1.upper()) for x,y1 in zip(worst,[r,cb,dz])]
        mingap=min(mingap,g)
        M=[acb(0),acb(0)]
        for v,c in zip(nus,C):
            z1=z+a*v
            c1=c*(-tau*v).exp()
            if j<N:
                M[0]+=c1*(tau*y*z1).exp()
            M[1]+=c1*mgf(tau,y,z1)
        for k,count in enumerate((N,FINE)):
            if j>=count: continue
            low,up=coeff(q,P,count,j)
            mul=arb(2 if j else 1)/count
            weights[k]+=mul*max(abs(low).upper(),abs(up).upper())
            for t in range(k,2):
                b=2*t+2*k
                lists[b]+=mul*(M[t]*low).real
                lists[b+1]+=mul*(M[t]*up).real
        if (j+1)%TILE==0 or j==J-1:
            blocks.append([t0,POINTS[i],(j//TILE)*TILE,j]+sum((fmt(u,77) for u in lists),[]))
            for j1 in range(6):
                sums[j1]+=lists[j1]
            lists=[arb(0) for _ in range(6)]
    # Uniform fast estimate through X=P. The slow entropy terms are
    # averaged analytically on the whole positive axis. Charge for the spill.
    alias=1/(q*P).expm1()
    basefast=arb(1000)*(q*P-(tau-a*P)).exp()
    b=tau/4
    basespill=20*mgf(tau,y,b)*((q+a-b)*P).exp()
    ans=[]
    budgets=[]
    assert all(w<1000 for w in weights)
    for t,k in [(0,0),(1,0),(1,1)]:
        h=2*t+2*k
        fast=basefast*weights[k]
        spill=t*basespill*weights[k]
        left=sums[h]-alias-fast-spill-k*high
        right=sums[h+1]+fast+spill+t*tail+k*high
        assert left>0 and right<1 and not left>right
        a0=left.lower()
        a1=right.upper()
        assert a0<a1
        ans.append((-a1.log()/tau,-a0.log()/tau))
        rel=[alias,fast,t*tail,spill,k*high,max(sums[h].rad(),sums[h+1].rad())]
        budgets.append([t0,POINTS[i],LABELS[len(ans)-1]]+
                   [ub(r/a0,25) for r in rel]+[ub((a1-a0)/a0,21)])
    assert ans[1][0]<ans[2][0] and ans[2][1]<ans[1][1]
    grid=[t0,POINTS[i],q0,P,N,J]+[ub(v,23) for v in [*weights,*worst]]+[
          fmt(mingap,18)[0]]+[ub(v,90) for v in [ray,edge,final,high]]
    return ans,grid,budgets,blocks

LABELS=['activity','entropy_band','entropy']
def gaps(ans,ys=None):
    x,m,y=thresholds() if ys is None else ys
    p=(m-x)/(y-x)
    return [(ans[1][t][0]-(1-p)*ans[0][t][1]-p*ans[2][t][1],
             ans[1][t][1]-(1-p)*ans[0][t][0]-p*ans[2][t][0]) for t in range(3)]

def run(t0,ys=None,bandwidth=4):
    if ys is None: ys=thresholds()
    a=[];gr=[];bt=[];blocks=[];values=[]
    for i in range(3):
        v,g,h,b=diagnostic(t0,i,ys[i],bandwidth)
        a.append(v)
        gr.append(g)
        bt.extend(h)
        blocks.extend(b)
        for r,name in zip(v,LABELS):
            values.append([t0,POINTS[i],name,fmt(r[0],17)[0],fmt(r[1],17)[1]])
    data=[]
    for name,(l,h) in zip(LABELS,gaps(a,ys)):
        data.append([t0,name,fmt(l,17)[0],fmt(h,17)[1]])
    print(*data,flush=True)
    return data,values,gr,bt,blocks

def main():
    ctx.prec=202;ctx.cap=9
    data=[[] for _ in range(5)]
    for t0 in HORIZONS:
        for dst,v in zip(data,run(t0)): dst.extend(v)
    save(data)

def save(data,prefix=""):
    for name,fields,v in zip(['chords','tails','grid','budgets','blocks'],[
          ['tau','curve','lo','hi'],['tau','point','curve','lo','hi'],
          ['tau','point','tilt','period','coarse','retained','weight_coarse','weight_retained',
           'fixed_point_error','inverse_norm','gram_distance','half_gap_min',
           'ray','vertical','last_piece','uncomputed'],
          ['tau','point','curve','alias','fast','event_outside','slow_outside',
           'high','ball_radius','total_relative_width'],
          ['tau','point','first','last']+[k+'_'+e+'_'+w for k in LABELS
              for e in ['minorant','majorant'] for w in ['lo','hi']]],data):
        emit(prefix+name,fields,v)

HORIZONS=['150.0480965','150.0480975','150.0464']+TAUS
if __name__=='__main__':
    main()
