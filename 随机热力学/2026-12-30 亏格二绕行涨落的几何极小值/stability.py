"""Quantitative sublevel test from the same Taylor polynomial, with two norms.
Rebuild vertex matrices independently using the outward decimal brackets.
"""
from tables import Ball as A, Q, BASE, emit, record, ctx, pair
from itertools import product
import csv, json
ctx.prec=216
def read(name):
    with (BASE/(name+'.csv')).open(encoding='utf8') as f:
        return list(csv.DictReader(f))
def pivots(M):
    ps=[]
    for i in range(6):
        p=M[i][i]
        assert p>0, p
        ps.append(p)
        for j in range(i+1,6):
            for k in range(i+1,6):
                M[j][k]-=M[j][i]*M[i][k]/p
    return ps
def main():
    D={d['multi_index']:A(d['finite_lo']).union(A(d['finite_hi'])) for d in read('derivatives')}
    def derivative(*idx):
        return D[''.join(str(j+1) for j in sorted(idx))]
    losses={d['indices']:Q(int(d['loss_hi'].replace('.','')),10**14) for d in read('variation')}
    row=max(sum(losses[''.join(sorted([i,j]))] for i in '123456') for j in '123456')
    n=json.loads((BASE/'neighborhood.json').read_text())
    assert n['tail_per_entry_lt']=='0.0001' and n['radius']=='1/1000'
    assert row+6*Q(1,10000)<Q(19,1000)
    G=[[2,Q(1,2),-2],[Q(1,2),2,-2],[-2,-2,5]]
    def norm(i,j):
        return G[i%3][j%3] if i//3==j//3 else 0
    u=A(2).sqrt()/3
    R=Q(1,1000)
    cap=Q(67,100)
    tau=Q(1,2**24)
    assert (2*u+R)**2-(u-R)**2<cap
    assert 2*R/u<Q(1,200)
    assert Q(9,100)*R**2/(2*cap)>tau
    assert Q(44,1000)*Q(199,200)**2/(2*cap)>Q(1,31)
    assert A(2)**(-24)<Q(1,10**7)
    out=[]
    for signs in product((-1,1),repeat=6):
        H=[[derivative(i,j)+R*sum(s*derivative(i,j,k) for k,s in enumerate(signs))
            -Q(19,1000)*int(i==j) for j in range(6)] for i in range(6)]
        for axis in range(7):
            g=[[Q(44,1000)*norm(i,j) if axis==0 else Q(9,100)*int(i==j==axis-1)
                for j in range(6)] for i in range(6)]
            pp=pivots([[H[i][j]-g[i][j] for j in range(6)] for i in range(6)])
            assert all(p>Q(1,100) for p in pp)
            out.append(dict(signs=''.join('+' if a>0 else '-' for a in signs),
                       test=['siegel','a','b','c','x','y','t'][axis],
                       **{k:x for j,p in enumerate(pp) for k,x in pair('pivot'+str(j+1),p,13).items()}))
    emit('stability',out)
    record('barrier',dict(global_gap='1/16777216', local_metric='1/31',
        local_coordinate='9/134', radius='1/1000', hessian_loss='19/1000',
        determinant_cap='67/100',metric_comparison='200/199',
        barrier_value='9/134000000', matrices=len(out),tests=7))
    print(len(out),'quantitative matrices certified')
if __name__=='__main__':
    main()
