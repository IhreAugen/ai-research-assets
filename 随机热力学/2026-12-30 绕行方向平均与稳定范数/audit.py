"""Audit the publications' numeric tables and reject deliberate corruptions."""
from tables import BASE,Q,Ball as A,record
from copy import deepcopy
import csv,json
import math

def load(name):
    with (BASE/(name+'.csv')).open(encoding='utf8') as f:
        return list(csv.DictReader(f))
def mid(row,k):
    lo,hi=rg(row,k)
    return (lo+hi)/2
def rg(row,k):
    a,b=row[k+'_lo'],row[k+'_hi']
    assert len(a.split(".")[1])==len(b.split(".")[1])
    unit=Q(1,10**len(a.split('.')[1]))
    lo=Q(a.replace('.',''))*unit
    hi=Q(b.replace('.',''))*unit
    assert 0<=hi-lo<=2*unit
    return lo,hi

def check(t):
    r,s,q,h,y,c,z,b,a=t
    assert list(map(len,t))==[77,339,275,35,55,10,165,25,29]
    pi=A.pi()
    for v in r+s:
        p=int(v['genus'])
        l,u=rg(v,'speed')
        assert 0<l<=u and p>=2
        i,j=rg(v,'alpha')
        assert Q(1,3)<i<=j<Q(1,2)
        tt,t2=rg(v,'t')
        assert t2>0 and tt>=0
        assert tt<=u*u*j/(p*pi) and t2>=l*l*i/(p*pi)
        L,H=rg(v,'leading')
        e=(1+(p-1)*pi/4)/(2*p)
        assert e*l*l<=H and e*u*u>=L
        X,Y=rg(v,'trial')
        e0,e1=rg(v,'excess')
        assert X>0 and Y>L and e0>0 and X-H<=e1 and Y-L>=e0
        assert e1<pi*pi*(p-1)/4
        f,g=rg(v,'fraction')
        assert e0<=g*pi*pi*(p-1)/4 and e1>=f*pi*pi*(p-1)/4
        x,y0=rg(v,'gap')
        old=rg(v,'centered_gap')
        assert x>0 and y0>=old[0] and y0+Y>=l*l/2 and x+X<=u*u/2
    for p in (2,4,16):
        rr=[v for v in s if int(v['genus'])==p]
        assert [int(v['index']) for v in rr]==list(range(-32,81))
        for u,v in zip(rr,rr[1:]):
            assert mid(u,'alpha')>mid(v,'alpha') and mid(u,'fraction')<mid(v,'fraction')
    for v in q:
        l,j,p=map(int,(v['j'],v['k'],v['p']))
        assert 1<=l<=j<=10 and Q(v['same'])==Q(p-1,p+l+j-1)
        gap=(2*Q(v['orthogonal'])+Q(v['same']))/3-Q(v['one_third'])
        assert Q(v['strict_chord_gap'])==gap and (gap>0)==(l>=2)
    for v in h:
        assert Q(v['error_bound_exact'])<Q(1,10**23)
        for name in ('K0','M0'):
            assert abs(mid(v,name+'_arb')-mid(v,name+'_series'))<Q(2,10**21)
    for v in y:
        p,speed=int(v['genus']),int(v['speed'])
        assert int(v['paired_seams'])==p//2
        m=min(p,speed*speed)
        l,u=rg(v,'uniform_excess')
        assert l<=m*Q(1,2**44)<=u and mid(v,'pair_excess')>u
    for v in c:
        p=int(v['genus'])
        assert mid(v,'stable_first')**2<mid(v,'stable_second')<1
        k=mid(v,'uniform_trial_quartic')
        assert abs(k-(p-1)/(16*pi*p*(p+1)))<Q(1,10**18)
        assert mid(v,'published_quartic_floor')>=k
    for v in z:
        assert Q(v['derivative'])==Q(v['transverse'])+Q(v['by_parts'])
        assert Q(v['length'])==int(v['V'])*Q(v['s'])**2
        assert Q(v['moment'])>0 and Q(v['energy'])>0
    for v in b:
        assert mid(v,'lhs')<=mid(v,'rhs')
    for v in a:
        assert Q(v['L'])==int(v['V'])*Q(v['s'])**2
        assert abs(mid(v,'integrated')+2*mid(v,'slope')-2)<Q(3,10**15)

def run():
    names=('brackets','speed','chord','crosschecks','seams','constants','patch','losses','transport')
    data=[load(n) for n in names]
    check(data)
    cases=[(0,'trial_lo'),(0,'alpha_hi'),(0,'t_hi'),(0,'leading_hi'),(0,'fraction_lo'),
           (0,'gap_hi'),(1,'index'),(1,'speed_hi'),(1,'excess_lo'),(2,'orthogonal'),
           (2,'same'),(2,'one_third'),(2,'strict_chord_gap'),(3,'K0_series_hi'),
           (3,'M0_arb_lo'),(3,'error_bound_exact'),(4,'paired_seams'),
           (4,'pair_excess_lo'),(4,'uniform_excess_hi'),(5,'stable_first_lo'),
           (5,'uniform_trial_quartic_hi'),(6,'by_parts'),(6,'s'),(7,'lhs_lo'),(8,'integrated_lo')]
    rejected=[]
    for i,k in cases:
        altered=deepcopy(data)
        altered[i][0][k]='345.000' if '.' in altered[i][0][k] else '345'
        try:check(altered)
        except AssertionError:rejected.append(names[i]+':'+k)
        else:raise AssertionError((i,k))
    record('audit',{'rows':dict(zip(names,map(len,data))),
        'rejected_mutations':rejected,'accepted_mutations':0,
        'symbolic_identities':json.loads((BASE/'identities.json').read_text())['count']})
    print('Audit accepted',sum(map(len,data)),'rows. Rejected',len(cases),'corruptions.')
if __name__=='__main__':run()
