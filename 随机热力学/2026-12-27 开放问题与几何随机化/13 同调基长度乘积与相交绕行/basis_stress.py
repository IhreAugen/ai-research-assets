"""Deterministic stress tests of the finite graph part of length_product.tex.

This is not a surface discretization theorem. A finite metric analogue of the
perimeter argument and the two integral incidence identities are tested. No
trajectories, GPU, browser, private paths or external files are used.
"""
from __future__ import annotations
from collections import defaultdict,deque
from dataclasses import dataclass
from math import ceil,log2,log,fsum
from pathlib import Path
import csv, sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
from sympy import Matrix

BASE=Path(__file__).resolve().parent

@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    L: float
    c: float

def chains(E,keep):
    """Prune leaves. Each returned chain stores original edges with orientation."""
    adj=defaultdict(list)
    for i in sorted(keep):
        e=E[i]
        adj[e.u].append((i,+1,e.v))
        adj[e.v].append((i,-1,e.u))
    deg={u:len(v) for u,v in adj.items()}
    q=deque(u for u in deg if deg[u]==1)
    while q:
        u=q.popleft()
        if deg[u]!=1:continue
        i,_,v=next(a for a in adj[u] if a[0] in keep)
        keep.remove(i);deg[u]-=1;deg[v]-=1
        if deg[v]==1:q.append(v)
    unseen=keep.copy()
    out=[]
    # Start at branch points, then consume pure-cycle components.
    for u in [v for v in adj if deg[v]>=3]+[v for v in adj if deg[v]==2]:
        for first in adj[u]:
            if first[0] not in unseen:continue
            walk=[]
            i,s,v=first
            while True:
                unseen.remove(i)
                walk.append((i,s))
                if v==u or deg[v]!=2:break
                i,s,v=next(a for a in adj[v] if a[0] in unseen)
            out.append((u,v,walk))
    assert not unseen
    return out

def short_cycle(C):
    """Breadth-first search on the graph of chains. Loops and parallel edges allowed."""
    adj=defaultdict(list)
    for j,(u,v,_) in enumerate(C):
        if u==v:return [(j,1)]
        adj[u].append((v,j,1));adj[v].append((u,j,-1))
    root=next(iter(adj))
    q=deque([root]); path={root:[]}; pedge={root:-1}
    while q:
        u=q.popleft()
        for v,j,s in adj[u]:
            if j==pedge[u]:continue
            if v not in path:
                pedge[v]=j;path[v]=path[u]+[(j,s)]
                q.append(v);continue
            if j==pedge[v]:continue
            a,b=path[u],path[v]
            i=0
            while i<min(len(a),len(b)) and a[i]==b[i]:i+=1
            return a[i:]+[(j,s)]+[(l,-o) for l,o in reversed(b[i:])]
    raise AssertionError("No cycle in a graph of positive rank")

def eliminate(E,k):
    active=set(range(len(E)))
    used=set()
    pivots=[]; rows=[]; charges=[]
    maxlen=0
    for r in range(k,0,-1):
        C=chains(E,active)
        cyc=short_cycle(C)
        maxlen=max(maxlen,len(cyc))
        assert len(cyc)<=2*ceil(log2(2*r+1))+3
        chain=C[max(cyc,key=lambda a:fsum(E[i].L for i,s in C[a[0]][2]))[0]][2]
        pivot=min((i for i,s in chain),key=lambda i:E[i].c)
        row=np.zeros(len(E),dtype=np.int64)
        for j,s in cyc:
            for i,t in C[j][2]:
                assert row[i]==0
                row[i]=s*t
        assert abs(row[pivot])==1
        assert all(row[t]==0 for t in pivots)
        # Exact conservation, including at suppressed vertices.
        net=defaultdict(int)
        for i in np.flatnonzero(row):
            net[E[i].u]+=int(row[i]);net[E[i].v]-=int(row[i])
        assert all(t==0 for t in net.values())
        d=fsum(E[i].L*E[i].c for i,_ in chain)
        L=fsum(E[i].L for i in np.flatnonzero(row))
        price=L*E[pivot].c
        assert price<=len(cyc)*d*(1+1.e-12)
        charges.append((price,d,len(cyc)))
        for i,t in chain:
            assert i not in used;used.add(i);active.remove(i)
        pivots.append(pivot);rows.append(row)
    assert not chains(E,active)
    assert fsum(v[1] for v in charges)<=fsum(e.L*e.c for e in E)*(1+1.e-12)
    return np.array(rows),pivots,charges,maxlen

def grid(rng,n,k,spread):
    """Sparse, nonuniform grid with marked terminal pairs."""
    grid=np.arange(n*n).reshape(n,n)
    u=np.r_[grid[:-1].ravel(),grid[:,:-1].ravel()]
    v=np.r_[grid[1:].ravel(),grid[:,1:].ravel()]
    L=np.exp(rng.uniform(-spread,spread,len(u)))
    weight=np.exp(rng.uniform(-2.,2.,len(u)))
    cost=L*weight
    pairs=rng.choice(n*n,2*k,replace=False)
    graph=csr_matrix((np.r_[L,L],(np.r_[u,v],np.r_[v,u])),shape=(n*n,n*n))
    ds=np.asarray(dijkstra(graph,directed=False,indices=pairs))
    return u,v,L,cost,pairs,ds

def exact_separation(ds,u,v,L):
    """Integrate one-ball-order separation over radius, without Monte Carlo.
    For radius t the earliest centre in A(t) union B(t) is uniform.
    The same scale must separate x,y exactly when this centre is in A xor B.
    """
    m=len(ds);H=fsum(1./j for j in range(1,m+1))
    worst=0.
    for i,j,ell in zip(u,v,L):
        a,b=ds[:,i],ds[:,j]
        x=np.unique(np.r_[a,b])
        if len(x)<2:continue
        # The left-endpoint convention evaluates the intervals just to the right.
        ia=x[:-1,None]>=a;ib=x[:-1,None]>=b
        sep=(ia^ib).sum(axis=1)/(ia|ib).sum(axis=1)
        val=np.diff(x)@sep
        rank=fsum(abs(a[z]-b[z])/(p+1) for p,z in enumerate(np.argsort(np.minimum(a,b))))
        assert val<=rank+1.e-9*max(1.,ell)
        assert rank<=H*ell+1.e-9*max(1.,ell)
        worst=max(worst,val/(H*ell))
    return worst

def hierarchy(rng,u,v,cost,pts,ds):
    """Refined dyadic cells. Keep uncovered cells for perimeter accounting."""
    m=len(pts);k=m//2
    first=2.**ceil(log2(max(1.,np.max(ds))))
    mind=np.min((ds[:,pts]+np.eye(m)*(2*first)))
    assert mind>0
    edges=[]; dual=[]; ids=np.zeros(ds.shape[1],dtype=np.int64)
    root_id=0; last_id=root_id
    R=first; obs=0.; raw=0.
    while R>=mind/32:
        p=rng.permutation(m)
        passmask=ds[p,:]<rng.uniform(R,2*R)
        which=np.where(passmask.any(0),np.argmax(passmask,axis=0),m)
        raw+=R*2*cost[which[u]!=which[v]].sum()
        _,cells=np.unique(ids*(m+1)+which,return_inverse=True)
        obs+=2*R*cost[cells[u]!=cells[v]].sum()
        fresh=cells+last_id+1;last_id=int(fresh.max())
        for node in np.unique(fresh[pts]):
            selected=fresh==node
            parent=np.unique(ids[selected]);assert len(parent)==1
            curr=cost[selected[u]!=selected[v]].sum()
            edges.append(Edge(int(parent[0]),int(node),12*R,float(curr)))
            # Oriented cut incidence on the added chords.
            d=selected[pts].astype(int)
            dual.append(d[::2]-d[1::2])
        ids=fresh
        R/=2
    assert obs<=2*raw*(1+1.e-11)
    assert len(np.unique(fresh[pts]))==m
    for i in range(k):
        x,y=map(int,fresh[pts[2*i:2*i+2]])
        length=rng.uniform(.005,.99)
        edges.append(Edge(x,y,length,length))
        e=np.zeros(k,dtype=np.int64);e[i]=1
        dual.append(e)
    return edges,np.asarray(dual),obs,raw



def trial(rng,n,k,spread,exact):
    u,v,L,cost,pts,ds=grid(rng,n,k,spread)
    worst=exact_separation(ds,u,v,L) if exact else None
    # Mix large and small dual rows without tying costs to the metric lengths.
    cost*=np.exp(rng.uniform(-5.,1.))
    E,D,obs,raw=hierarchy(rng,u,v,cost,pts,ds)
    P,piv,prices,lmax=eliminate(E,k)
    B=P[:,-k:]
    assert np.array_equal(B@D.T,P)
    detB=int(Matrix(B.tolist()).det(method='domain-ge'))
    assert abs(detB)==1
    M=Matrix(D[piv,:].tolist())
    assert abs(int(M.det(method='domain-ge')))==1
    # High-cost rows can be replaced one at a time by a seam in their support.
    # The low rows here are the tree cuts themselves (single split in the
    # combinatorial model). Surface component selection is proved in the text.
    for row,edge in enumerate(piv):
        if E[edge].c<1:continue
        w=M.row(row)
        col=M.inv(method="DM")[:,row]
        found=next((j for j in range(k) if w[j] and abs(col[j])==1),None)
        assert found is not None
        M[row,:]=Matrix.eye(k).row(found)
    assert abs(int(M.det(method='domain-ge')))==1
    budget=fsum(e.L*e.c for e in E)
    spent=fsum(v[0] for v in prices)
    H=fsum(1/j for j in range(1,2*k+1))
    return [k,n,spread,len(E),detB,lmax,spent/budget,obs/(2*raw),obs/(H*(cost@L)),worst]

def misc_multigraph():
    # Chord + long bridge, loop, parallel edges, and disconnected components.
    e=[Edge(0,0,1,2),Edge(0,1,.2,1),Edge(1,2,1,4),Edge(2,1,2,.1),
       Edge(7,8,.25,1),Edge(8,9,6,8),Edge(9,7,2,9),Edge(9,10,2,.25)]
    P,J,_,_=eliminate(e,3)
    assert abs(Matrix(P[:,J].tolist()).det())==1
    assert np.all(P[:,[1,7]]==0)

def main():
    full='--full' in sys.argv
    rng=np.random.default_rng(27122026)
    misc_multigraph()
    rows=[]
    for k in ([1,2,3,4,6,8,12,16,24,32] if full else [1,2,3,6]):
        n=int(np.ceil(np.sqrt(2*k)))+4
        for z in range(24 if full else 4):
            rows.append(trial(rng,n,k,(0.,2.,6.,10.)[z%4],z<4))
        print("cycles",k,"trials",len(rows),flush=True)
    write='basis_stress.csv' if full else 'basis_quick.csv'
    with open(BASE/write,'w',encoding='utf8',newline='') as f:
        w=csv.writer(f)
        w.writerow('rank grid_side log_spread edges chord_det max_chains charged_ratio refinement_ratio random_refined_cost max_exact_separation'.split())
        w.writerows(rows)
    print("all incidence, elimination, cut and exact determinant checks passed")
    print("max(sum(selected prices)/total cost)",max(r[6] for r in rows))
    print("max(refined cost/(2*unrefined))",max(r[7] for r in rows))
    print("max(integrated probability/(H_m*edge length))",max(r[9] for r in rows if r[9] is not None))
    print("worst deterministic comparisons only; a random realization need not obey its mean")
if __name__=="__main__":main()
