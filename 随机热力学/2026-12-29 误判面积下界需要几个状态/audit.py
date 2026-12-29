"""Diagnostics from channel records, Poisson covariances and direct integrals.

No trajectory sampling. Only the interval pipelines supply directed bounds.
"""
import csv
import json
import math
import numpy as np
import networkx as nx
from flint import arb as A, ctx
from certify import savecsv,savejson,ROOT
from network import gram,covariant,folded,positive_ring,rare,recover,topology,ring,build
from scipy.optimize import brentq

def read(name):
    with (ROOT/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f))

def load(name):
    return json.loads((ROOT/name).read_text(encoding='utf8'))

def test_network(mass,edges,e,lam,target_sig,target_P,area):
    s,p,d=gram(mass,edges,lam)
    c,K,dopt=covariant(mass,edges,lam)
    residual=abs(d@K@d-p)
    size=2**math.ceil(math.log2(max(512,40/e)))
    val=folded(mass,edges,e,lam,N=size)
    new=folded(mass,edges,e,lam,N=2*size)
    assert abs(s-target_sig)<3.e-10 and abs(p-target_P)<2.e-10
    assert abs(p-c)<2.e-10 and residual<2.e-10
    assert abs(new-val)<2.e-10 and abs(new-area)<3.e-10
    return (s,p,c,residual,size,val,new,abs(new-val),abs(new-area))

def zero():
    rows=read('channels.csv')
    bins=read('targets.csv')
    out=[]
    for group in bins:
        r,n,d=[int(group[f]) for f in ['ring','num','den']]
        current=[row for row in rows if all(row[k]==group[k] for k in ['ring','num','den'])]
        assert len(current)==2*r+1
        rates=[(int(v['i']),int(v['j']),float(A(v['rate_ij'])),float(A(v['rate_ji'])))
               for v in current]
        m,edges=recover(2*r,rates)
        for idx,(i,j,a,b) in enumerate(edges):
            assert abs(a-float(A(current[idx]['flow_ij'])))<1e-10
            assert abs(b-float(A(current[idx]['flow_ji'])))<1e-10
        # Bound the numerical imbalance after recovering the stationary
        # law, then restore the design's exactly balanced bridge.
        bridge=edges[-1]
        assert abs(bridge[2]-bridge[3])<2.e-10
        edges[-1]=(bridge[0],bridge[1],bridge[2],bridge[2])
        e=float(group['bias_lo'])
        tau=float(group['tau_lo'])
        out.append([r,n,d,e,tau,*test_network(m,edges,e,0.,4.,.58,tau)])
    cols=['ring','num','den','bias','target','sigma','P_gram','P_cov','clock_residual',
          'half_mesh','first','second','mesh_change','overlap_residual']
    savecsv('recovered',cols,out)
    return dict(inputs=len(out),max_sigma_error=max(abs(a[5]-4) for a in out),
        max_both_costs_error=max(max(abs(a[6]-.58),abs(a[7]-.58)) for a in out),
        max_readout_error=max(a[8] for a in out),
        max_refinement=max(a[-2] for a in out),max_integral_error=max(a[-1] for a in out))

def phase_curves():
    """Rebuild the single-bridge path using only the full matrices."""
    out=[]
    top=brentq(lambda e:math.atanh(e)/e-1.16,.05,.95,xtol=1e-15)
    slope=2*math.sqrt(3)-3
    c=10+6*math.sqrt(3)
    q=.15
    for r in (2,3):
        for e in np.r_[np.geomspace(.006,.1,17),np.linspace(.11,top-.0003,65),top]:
            D=2*e/math.atanh(e)
            J=c*D*q*(1-q)
            net=lambda p:build(r,e,p,q*D,(1-q)*D,J)
            f=lambda p:gram(*net(p),0)[1]-.58
            p=q if e==top else brentq(f,q,.9999,xtol=1e-14)
            m,flows=net(p)
            sigma,P,_=gram(m,flows,0)
            A=folded(m,flows,e,0,max(512,math.ceil(35/e)))
            base=.5*math.atanh(e)/e
            symmetric=base+(.58-base)*(2+c)/(2*c)*(1-1/math.sqrt(1+2*c+c*c*e*e))
            assert abs(P-.58)<2e-10 and abs(sigma-4)<1e-10
            assert .5+.08*slope<A<=.58+1e-10
            out.append([r,e,p,J,sigma,P,A,symmetric,A-symmetric])
    savecsv('path',['ring','bias','p','bridge','sigma','P','area','symmetric','difference'],out)
    return len(out)

def positive():
    data=load('cutoff.json')
    low=data['low']
    target=float(A(low['contacts'][-1]))
    out=[]
    for r in (2,3):
        for e in (.3,.2,.15,.1,.07,.05,.025,.02,.0125,.01):
            J=e**3
            m,edges,p,d1,d2,shift,l,u=positive_ring(2/3,2.,e,J,r,1.)
            sig,price,d=gram(m,edges,1.)
            pc,K,v=covariant(m,edges,1.)
            assert max(abs(price-4),abs(pc-4),abs(sig-1),abs(d@K@d-price))<3e-9
            def unc(c):
                return 1-1/math.sqrt(1+2*c+c*c*e*e)
            no_bridge=p*unc(p/d1)+(1-p)*unc((1-p)/d2)
            N=max(1024,math.ceil(40/e))
            v0=folded(m,edges,e,1,N=N)
            v1=folded(m,edges,e,1,N=N*2)
            assert target<v1<no_bridge and abs(v1-v0)<3e-10
            if e in (.1,.01):
                row=next(t for t in low['rows'] if t['ring']==r and abs(float(A(t['bias']))-e)<1e-15)
                assert abs(float(A(row['b_free']))-no_bridge)<5e-11
                assert abs(float(A(row['D1']))-d1)<5e-11
            out.append([r,e,J,p,d1,d2,shift,l,u,sig,price,pc,N,v0,v1,abs(v1-v0),no_bridge,target,v1-target])
    savecsv('two_contacts',['ring','bias','bridge','p','D1','D2','added_D1','low','high','sigma','P_gram','P_cov',
        'half_mesh','first','second','mesh_change','uncoupled_cap','limit','gap'],out)
    rare_rows=[]
    for s in (2,4):
        for goal in [10+6*math.sqrt(3),27.]:
            for R in (8,16,32,64,100,128,256):
                m,flows,D,I=rare(s,.2,goal,1.,.1,R)
                sig,price,d=gram(m,flows,1.)
                pc,K,_=covariant(m,flows,1.)
                assert abs(sig-.2)<3e-11 and abs(price-goal)<4e-10 and abs(pc-goal)<4e-9
                if R==100:
                    ref=next(t for t in data['high'] if t['states']==s and abs(goal-float(A(t['price'])))<1e-10)
                    h=ref['rows'][0]
                    assert abs(D-float(A(h['base_lo'])))<5e-13
                    assert abs(I-float(A(h['I'])))<5e-13
                rare_rows.append([s,goal,R,D,I,2*R*I/.2,sig,price,pc,abs(d@K@d-price)])
    savecsv('rare_flows',['states','x','R','base','I','entropy_share','sigma','P_gram','P_cov','readout_residual'],rare_rows)
    return dict(two_contact_examples=len(out),max_angular_change=max(a[-4] for a in out),
             max_cost_error=max(max(abs(a[10]-4),abs(a[11]-4)) for a in out),rare_examples=len(rare_rows),
             max_rare_cost_error=max(max(abs(a[7]-a[1]),abs(a[8]-a[1])) for a in rare_rows))

def regimes(G):
    cycles=[frozenset(c) for c in nx.simple_cycles(G)]
    # An independent exhaustive test over vertex partitions.
    exists=any(C.isdisjoint(D) for C in cycles for D in cycles)
    verts=set(G.nodes)
    n=len(verts)
    def cyclic(V):
        h=G.subgraph(V)
        return h.number_of_edges()+nx.number_connected_components(h)>len(V)
    brute=any(cyclic(left) and cyclic(verts-left) for left in
        ({v for v in verts if mask&(1<<v)} for mask in range(1,2**(n-1)))
        if min(len(left),n-len(left))>=3)
    assert exists==brute
    covered=set().union(*cycles)==verts
    H=G.copy()
    H.remove_edges_from(list(nx.bridges(G)))
    assert covered==all(H.degree(v)>0 for v in verts)
    rank=G.number_of_edges()-n+1
    assert (len(cycles)>=2)==(rank>=2)
    return exists,covered,rank

def graphs():
    rows=[]
    for i,G in enumerate(nx.graph_atlas_g()):
        if len(G)<2 or not nx.is_connected(G):continue
        lower,upper,rank=regimes(G)
        assert not lower or len(G)>=6 and G.number_of_edges()>=7
        assert rank<2 or len(G)>=4 and G.number_of_edges()>=5
        rows.append([i,len(G),G.number_of_edges(),rank,int(lower),int(upper),int(rank>=2),
                     ' '.join(str(a)+'-'+str(b) for a,b in G.edges)])
    savecsv('graphs',['atlas_id','states','channels','rank','two_disjoint','every_vertex_cyclic',
            'rank_ge_two','edges'],rows)
    # A triangle and a square have no common divisor in their lengths.
    # Give every edge a common bias and each site mass proportional to
    # the outgoing stationary current, including the shared vertex.
    e=brentq(lambda x:math.atanh(x)/x-1.16,.1,.9)
    h=1/(.58*e)
    m=np.zeros(6)
    net=[]
    for loop,share in (([0,1,2],.4),([0,3,4,5],.6)):
        j=share*h/len(loop)
        for i,k in zip(loop,loop[1:]+loop[:1]):
            net.append((i,k,j*(1+e)/(2*e),j*(1-e)/(2*e)))
            m[i]+=j/h
    report=test_network(m,net,e,0,4,.58,.58)
    return dict(connected=len(rows),at_least_two_cycles=sum(a[6] for a in rows),
        disjoint=sum(a[4] for a in rows),covered=sum(a[5] for a in rows),
        whole_range=sum(a[4]*a[5] for a in rows),
        triangle_square=dict(masses=m.tolist(),flows=net,epsilon=e,sigma=report[0],price=report[1],tau=report[6]))

def record():
    ctx.prec=256
    summary=dict(zero=zero(),path_points=phase_curves(),positive=positive(),topology=graphs())
    savejson('audit',summary)
    print(summary['zero'],summary['positive'])
    print('atlas',summary['topology']['connected'],'graphs, triangle-square area',
          summary['topology']['triangle_square']['tau'])

if __name__=='__main__':
    record()
