"""Read back public evidence. Mutation checks operate in memory."""
from copy import deepcopy
from fractions import Fraction as Fr
from itertools import product
import json
import csv
from pathlib import Path
from order import (Q,Ball,Mat,edges,order,verify_support,record,BASE,
                   hits,msum,pair)
from scalar import verify,scalar
from rational import check
from witness import model,one

def rows(n):
    with (BASE/(n+'.csv')).open(encoding='utf8',newline='') as f:
        return list(csv.DictReader(f))
def read(n):
    return json.loads((BASE/(n+'.json')).read_text(encoding='utf8'))
def matrix(n,ls):
    T=Mat(n,n)
    for i,j,v in ls:
        assert not T[i,j] and 0<=i<n and 0<=j<n
        T[i,j]=Q(v)
    return T

def confirm_example(e):
    s,L,f,m,k,extra=e['family']
    n=e['n']
    assert n==s+L+f
    F=matrix(n,e['hidden'])
    U=matrix(n,e['visible'])
    h=list(map(Q,e['h']))
    p=list(map(Q,e['test_pi']))
    assert min(h)>0 and min(p)>0 and sum(p)==1
    G,P,T,V,R,S=order(F,U)
    # Check directly on un-tilted fluxes with the visible fluxes transposed.
    a=msum(U.transpose())
    b=msum(U)
    d=[a[i]-b[i] for i in range(n)]
    residual=[d[i]+sum(F[i,j]*(h[j]/h[i]-1) for j in range(n)) for i in range(n)]
    assert list(map(Q,e['residual']))==residual
    score=V+sum(Ball(z)*Ball(x).log() for z,x in zip(d,h))
    bound=(score-Ball(max(r/w for r,w in zip(residual,p))))/S
    assert pair('weighted',bound)=={k:v for k,v in e['bounds'].items() if k.startswith('weighted')}
    assert e==one(*e['family'],save=True)
def confirm_piece(rs):
    verify(rs)
    check(rs)
def confirm_limits(rs):
    assert len(rs)==97
    for n,r in enumerate(rs,4):
        assert (int(r['n']),int(r['lower']),int(r['upper_old']))==(n,n-2,2*n-3)
        assert Q(r['upper'])==scalar(n)
        assert Fr(r['upper_new_lo'])<=Fr(r['upper'])<=Fr(r['upper_new_hi'])
def confirm_bounds(rs):
    assert len(rs)==275
    assert len({tuple(r[k] for k in ('n','s','m','L','fast','power','extra')) for r in rs})==len(rs)
    for r in rs:
        n,L,k=map(int,(r['n'],r['L'],r['power']))
        s,m=int(r['s']),int(r['m'])
        assert 3<=s<=n and (s+1)//2<=m<=s*(s-1)//2
        assert n>=4 and k>0 and 1<=L<=n-3
        for field in ('flat','weighted','hit_cap','order_per_J','visible_per_J'):
            lo,hi=[Fr(r[field+'_'+side]) for side in ('lo','hi')]
            assert 0<=hi-lo<=Fr(2,10**12)
        assert Fr(r['flat_lo'])<Fr(r['hit_cap_hi'])
        assert Fr(r['weighted_lo'])<Fr(r['hit_cap_hi'])
        if k==512:
            assert L+1-Fr(1,50)<Fr(r['weighted_lo'])<L+1
        if r['extra']=='0':
            assert int(r['s'])+L+int(r['fast'])-1==n
            assert Fr(r['weighted_lo'])<Fr(r['trace_cap_hi'])<=L+1
        else:
            assert int(r['s'])==n and r['trace_cap_hi']==''

def check_clocks(rs):
    from flint import ctx
    ctx.prec=512
    assert len(rs)==32
    names=['flat','weighted']+['dust'+str(i) for i in (3,6,9,12,15,30)]
    for n in range(4,8):
        group=[r for r in rs if int(r['n'])==n]
        assert [r['case'] for r in group]==names
        F,U,h,z=model(3,n-3,False,2,6)
        G,P,T,V,R,S=order(F,U)
        inc=list(hits(G,P))
        A=msum(U.transpose())
        B=msum(U)
        weights=[max(Q(0),A[i]-B[i]+sum(F[i,j]*(h[j]/h[i]-1) for j in range(n)))+Q(1,n)
                 for i in range(n)]
        for r in group:
            if r['case']=='weighted':
                w=[p/sum(weights) for p in weights]
            else:
                t=Q(1,n) if r['case']=='flat' else Q(1,10**int(r['case'][4:]))
                w=[(1-(n-3)*t)/3]*3+[t]*(n-3)
            x=Q(r['root_left'])
            y=Q(r['root_right'])
            assert 0<x<y and y-x<Q(1,10**44)
            def slope(z):
                return sum(p*b/(a+p*z) for p,(a,b,d) in zip(w,inc))-1
            assert slope(x)>0 and slope(y)<=0
            # Independent endpoint with the opposite tangent.
            cut=sum(Ball(b)*Ball(1+p*y/a).log() for p,(a,b,d) in zip(w,inc))-Ball(y)
            floor=1+cut/S
            ceiling=floor+Ball((x-y)*slope(y))/S
            assert Ball(Q(str(Fr(r['scalar_upper_lo']))))<floor
            assert Ball(Q(str(Fr(r['scalar_upper_hi']))))>ceiling
            assert Ball(Q(str(Fr(r['excess_lo']))))<floor-1 and Ball(Q(str(Fr(r['excess_hi']))))>ceiling-1
        assert Fr(group[0]['scalar_upper_hi'])<Fr(group[1]['field_or_one_lo'])
        assert Fr(group[4]['scalar_upper_hi'])<Fr(group[0]['field_or_one_lo'])

def crosscheck():
    cases={(r['n'],r['case']):r for r in rows('contacts')}
    for r in rows('spectra'):
        if int(r['case'])<24:
            c=cases[r['n'],r['case']]
            for fld in ('V','S','hit_cap'):
                assert abs(Fr(r[fld])-Fr(c[('hit_upper' if fld=='hit_cap' else fld)+'_lo']))<Fr(1,10**7)
    for r in rows('cuts'):
        if int(r['case'])<24:
            c=cases[r['n'],r['case']]
            assert c['R_lo']==r['R_lo'] and c['R_hi']==r['R_hi']
    assert read('cut_check')['networks']==len(rows('cuts'))==150
    assert read('contacts_check')['networks']==len(cases)==146
    assert read('path_check')['networks']==len(rows('laplace'))==126
    assert read('spectra_check')['networks']==len(rows('spectra'))==156
    assert read('ring_check')['rings']==len(rows('rings'))==242
    assert read('ring_check')['junctions']==len(rows('blocks'))==25
    assert len(rows('probes'))==194 and len(rows('obstruction'))==44
    return len(cases)
def main():
    if not __debug__:
        raise RuntimeError('Do not use -O')
    examples=read('examples')
    assert len(examples)==3
    for r in examples:
        confirm_example(r)
    p=rows('pieces')
    v=rows('witness')
    lim=rows('limits')
    confirm_piece(p)
    confirm_limits(lim)
    confirm_bounds(v)
    rec=crosscheck()
    reject=[]
    def fail(label,fn,arg):
        try:
            fn(arg)
        except AssertionError:
            reject.append(label)
        else:
            raise RuntimeError('mutation accepted '+label)
    for key,j,val in [('h',1,'3'),('residual',1,'12'),('test_pi',1,'1/3'),
                       ('family',4,5),('h',2,'0')]:
        a=deepcopy(examples[0])
        a[key][j]=val
        fail(str((key,j,val)),confirm_example,a)
    for key in ('visible','hidden'):
        a=deepcopy(examples[0])
        a[key][0][2]='1/9'
        fail(key+'_different',confirm_example,a)
        a=deepcopy(examples[0])
        a[key].pop()
        fail(key+'_missing',confirm_example,a)
    for key in ('weighted_lo','hit_cap_hi'):
        a=deepcopy(examples[0])
        a['bounds'][key]='0.5'
        fail(key,confirm_example,a)
    for key,val in [('lo','2'),('eta','0'),('hi','8')]:
        a=deepcopy(p)
        a[11][key]=val
        fail('sign_'+key,confirm_piece,a)
        fail('rational_'+key,check,a)
    fail('gap',confirm_piece,p[:-1])
    fail('rational_gap',check,p[:-1])
    for r,k,v0 in [(lim,'upper','5'),(lim,'upper_new_hi','1'),
                   (v,'weighted_lo','9'),(v,'s','4'),(v,'power','0')]:
        a=deepcopy(r)
        a[0][k]=v0
        fail('table_'+k,confirm_limits if r is lim else confirm_bounds,a)
    fail('witness_row_missing',confirm_bounds,v[:-1])
    clocks=rows('masses')
    check_clocks(clocks)
    for key,val in [('root_left','0'),('root_right','1'),('scalar_upper_hi','1'),('excess_lo','3')]:
        a=deepcopy(clocks)
        a[0][key]=val
        fail('clock_'+key,check_clocks,a)
    assert len(reject)==29
    record('audit',dict(examples=len(examples),matched=rec,rejected=reject))
    print('rejected',len(reject),'mutations')
if __name__=='__main__':
    main()
