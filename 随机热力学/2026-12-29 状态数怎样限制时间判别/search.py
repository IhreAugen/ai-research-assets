"""Finite-horizon search at x=4, v=1. Discovery only. Replay in Arb separately."""
import numpy as np
from math import exp, tanh
from scipy.optimize import brentq,minimize
from scipy.special import ive
import functools
m=2*tanh(1.)
def family(name,P):
    if name.startswith('four'):
        if name=='four_sym':
            z,y1,y2,y3=P
            a=(1-z)/2
            weights=[1-a,a,z,a,1-a,1]
            levels=[y1,y2,y3,y2,y1,1.]
        else:
            p,r,y1,y2,y3,y4,y5=P
            z=1-p-r
            weights=[1-p,p,z,r,1-r,1]
            levels=[y1,y2,y3,y4,y5,1.]
        return (4,[(0,1),(0,2),(1,2),(1,3),(2,3),(3,0)],weights,levels)
    if name=='split':
        a,y1,y2=P
        return (4,[(0,1),(1,2),(2,0),(1,3),(3,0)],[1,a,a,1-a,1-a],[1,y1,y1,y2,y2])
    n=len(P)//2+1
    return (1,[(0,0)]*n,[*P[:n-1],1.],[*P[n-1:],1.])

def design(name,P):
    n,edges,a,t=family(name,P)
    a=np.array(a,dtype=float)
    t=np.array(t,dtype=float)
    if min(a)<=0 or min(t)<=0:
        raise ValueError('positive parameters only')
    a=a/a.sum()
    fac=brentq(lambda u:2*u*(t@a)-m*(a@(1/np.tanh(u*t))),.000001,1.e3,xtol=3.e-15)
    t=t*fac
    w=a/np.tanh(t)
    w/=w.sum()
    mu=np.zeros(n)
    for (i,j),v in zip(edges,w):
        mu[i]+=v/2
        mu[j]+=v/2
    return n,edges,a,t,w,mu

@functools.lru_cache(None)
def walk(n,edges,r):
    # Dynamic indexing by (endpoint, edge flux vector). Reuse across all objectives.
    ns=[(i,(0,)*len(edges)) for i in range(n)]
    adj=[[] for i in range(n)]
    for l,(i,j) in enumerate(edges):
        adj[i].append((j,l,1));adj[j].append((i,l,-1))
    ops=[]
    for j in range(1,r+1):
        keys={}
        frm=[]; dst=[]; wt=[]
        for row,(i,c) in enumerate(ns):
            for k,l,sign in adj[i]:
                v=(k,c[:l]+(c[l]+sign,)+c[l+1:])
                ind=keys.setdefault(v,len(keys))
                frm.append(row);dst.append(ind);wt.append(2*l+int(sign<0))
        ns=list(keys)
        ops.append((np.array(frm),np.array(dst),np.array(wt)))
    return ops
def pathscore(name,P,x=4.,r=15):
    n,edges,a,t,w,mu=design(name,P)
    forward=[]
    reverse=[]
    for (i,j),s,v in zip(edges,t,w):
        f=v*(1+tanh(s))/2
        g=v-f
        forward.extend((f/mu[i],g/mu[j]))
        reverse.extend((g/mu[i],f/mu[j]))
    forward=np.array(forward);reverse=np.array(reverse)
    p=mu.copy()
    q=mu.copy()
    e=exp(-x)
    val=e
    for j,(fr,to,key) in enumerate(walk(n,tuple(edges),r),1):
        p=np.bincount(to,p[fr]*forward[key])
        q=np.bincount(to,q[fr]*reverse[key])
        e*=x/j
        val+=e*np.minimum(p,q).sum()
    return val
@functools.lru_cache(None)
def displacements(k,r):
    # Enumerate net independent marked counts.
    def sub(k,m):
        if k==0:
            yield ()
        else:
            for i in range(-m,m+1):
                for b in sub(k-1,m-abs(i)):
                    yield (i,)+b
    return np.array(list(sub(k,r)))
def ring(name,P,x=4.,r=19):
    _,edges,a,t,w,mu=design(name,P)
    lengths=len(t)
    D=displacements(lengths,r)
    z=x*w/np.cosh(t)
    u=ive(np.arange(r+1)[:,None],z[None,:])
    cs=np.prod(u[abs(D),np.arange(lengths)[None,:]],axis=1)
    return exp(z.sum()-x)*(cs@np.exp(-abs(D@t)))
def run(name,P,steps=None):
    f=ring if name=='ring' else pathscore
    def score(P):
        try:
            return f(name,P)
        except ValueError:
            return 1.+sum(max(0,-v) for v in P)
    for i in range(3 if steps is None else steps):
        ans=minimize(score,P,method='Nelder-Mead',
                     options=dict(xatol=3.e-8,fatol=1.e-13,maxiter=1600))
        P=ans.x
    print(name, 'short objective', ans.fun*50,'rounded',np.round(P,6),
        'longer cutoff',(ring(name,P,r=23) if name=='ring' else pathscore(name,P,r=20))*50,'weights and t',*[np.round(z,6) for z in design(name,P)[3:5]],flush=True)
    return P


@functools.lru_cache(None)
def lazywalk(n,edges,r):
    # A separate array for the null steps avoids sorting time-ordered paths.
    ns=[(i,(0,)*len(edges)) for i in range(n)]
    adj=[[] for _ in range(n)]
    for l,(i,j) in enumerate(edges):
        adj[i].append((j,l,1));adj[j].append((i,l,-1))
    ops=[]
    for j in range(1,r+1):
        keys={u:h for h,u in enumerate(ns)}
        frm=[]; dst=[]; wt=[]
        for row,(i,c) in enumerate(ns):
            for k,l,sign in adj[i]:
                v=(k,c[:l]+(c[l]+sign,)+c[l+1:])
                ind=keys.setdefault(v,len(keys))
                frm.append(row);dst.append(ind);wt.append(2*l+int(sign<0))
        ops.append((np.asarray(frm),np.asarray(dst),np.asarray(wt),np.asarray([i for i,c in ns]),len(keys)))
        ns=list(keys)
    return ops

def dwell(P,x=4.,L=1.15,r=15):
    try:
        n,edges,a,t,w,mu=design('four',P[:-3])
    except ValueError:
        return 1.
    e=mu.copy()
    mu=mu*np.r_[P[-3:],1.]
    if min(mu)<=0:
        return 1.
    mu/=mu.sum()
    stay=1-e/mu/L
    if min(stay)<0:
        return .5-min(stay)
    forward=[]
    reverse=[]
    for (i,j),s,v in zip(edges,t,w):
        f=v*(1+tanh(s))/2
        g=v-f
        forward.extend((f/mu[i]/L,g/mu[j]/L))
        reverse.extend((g/mu[i]/L,f/mu[j]/L))
    forward=np.array(forward);reverse=np.array(reverse)
    p=mu.copy()
    q=mu.copy()
    prob=exp(-x*L)
    val=prob
    for j,(fr,to,key,idx,size) in enumerate(lazywalk(n,tuple(edges),r),1):
        u=np.bincount(to,p[fr]*forward[key],minlength=size)
        v=np.bincount(to,q[fr]*reverse[key],minlength=size)
        u[:len(p)]+=p*stay[idx]
        v[:len(q)]+=q*stay[idx]
        p,q=u,v
        prob*=x*L/j
        val+=prob*np.minimum(p,q).sum()
    return val
def speeds(P,r=15):
    for _ in range(2):
        sol=minimize(lambda y:dwell(y,r=r),P,method='Nelder-Mead',
                     options=dict(xatol=3e-7,fatol=1e-13,maxiter=1300))
        P=sol.x
    print('variable',r,50*sol.fun,'rounded',np.round(P,6),'longer cutoff',50*dwell(P,r=22),flush=True)
    return P
if __name__=='__main__':
    for a in [[.36,.37,.96,1.13,.8,1.16,.95],[.4,.25,1.1,.8,1.15,.85,1.1],[.3,.4,.75,1.15,.78,1.18,.95],[.25,.45,.91,1.05,.75,1.15,1.0]]:
        run('four',a,2)
    run('split',[.45,1.12,.88])
    run('four_sym',[.32,.95,1.18,.85],2)
    run('ring',[1.,.75])
    run('ring',[1.,1.,.7,.85])

    speeds([.279789,.239908,1.029365,.753278,1.071572,.69866,1.03681,1.,1.,1.])
    speeds([.375932,.367548,.959965,1.126734,.804877,1.157702,.948278,1.,1.,1.])
    run('four_sym',[.48,1.03,.73,1.07])
    run('four',[.275,.22,1.034,.76,1.068,.7,1.04])
