"""Consistency tests on primary enclosures, local certificates and covering data.

The tree itself is proved by the recursive verifier, not by its count totals.
The separate audit is intended to expose stale, mismatched or edited data.
"""
from tables import BASE, record, Ball as A, Q, ctx
from fractions import Fraction as R
from copy import deepcopy
from itertools import product, combinations_with_replacement
import csv, json, math

tables=('shells','boxes','hessian','units','pairs','vertices','derivatives','variation',
        'outer','cover','tails','examples','rechecks','slice','stability')
meta=('exact','bolza','period','neighborhood','critical','closure','barrier')
def load():
    data={}
    for n in tables:
        with (BASE/(n+'.csv')).open(encoding='utf8') as f:
            data[n]=list(csv.DictReader(f))
    for n in meta:
        data[n]=json.loads((BASE/(n+'.json')).read_text(encoding='utf8'))
    return data
def rg(d,k):
    a,b=d[k+'_lo'],d[k+'_hi']
    narrow=len(a.split('.')[1])
    assert narrow==len(b.split('.')[1]) and narrow>0
    x,y=R(a),R(b)
    assert 0<=y-x<=R(2,10**narrow)
    return x,y
def num(d,k):
    x,y=rg(d,k)
    return (x+y)/2
def ball(x):
    return A(Q(x.numerator,x.denominator))
def enclose(d,k,z):
    x,y=rg(d,k)
    assert ball(x)<=z<=ball(y),(k,z)
def dyadic(s):
    x=float.fromhex(s)
    assert math.isfinite(x) and x.hex()==s
    return R(x)

def special(t):
    ex=t['exact']
    b=t['bolza']
    p=3*A(2).log()/4
    enclose(ex,'phi',p)
    enclose(b,'bolza_phi',p)
    enclose(ex,'long_time',p/(6*A.pi()))
    enclose(ex,'directional_kurtosis',p/(2*A.pi()))
    enclose(ex,'low_speed',p/(48*A.pi()))
    enclose(ex,'difference_from_printed',A('.51986038541995901150')-p)
    assert ex['solution_in_units_log2']==dict(I='-3/16',E='3/16',O='7/16',K='3/4',W='19/16')
    assert len(t['slice'])==181
    for j,row in enumerate(t['slice']):
        assert int(row['j'])==j and R(row['t'])==R(j,360)
        a,b0=rg(row,'phi')
        l,h=rg(row,'excess')
        assert ball(a-h)<p<ball(b0-l)
        if j==120:
            assert l<=0<=h and ball(a)<p<ball(b0)
        else:
            assert l>0 and ball(a)>p
    rr=t['shells']
    assert len(rr)==b['max_total_index']==96 and 1+sum(int(d['terms']) for d in rr)==b['terms']==470229
    for j,d in enumerate(rr,1):
        assert int(d['n'])==j and int(d['terms'])==sum(2*math.isqrt(4*i*(j-i)+1)+1 for i in range(j+1))
        assert int(d['even_c'])==-int(d['odd_c'])
        assert int(d['even_mc'])+int(d['odd_mc'])==4
        # Integer checks on the two signed sums in each of the 96 shells.
        lo,hi=rg(d,'partial')
        a,h=rg(d,'tail_bound')
        assert a>=0 and ball(lo-h)<p<ball(hi+h)
        if j>1:assert h<prev
        prev=h
    assert h<R(1,10**34)
    r=t['boxes']
    assert len(r)==24
    for j,d in enumerate(r,1):
        assert int(d['max_index'])==j
        u,v=rg(d,'box')
        L,H=rg(d,'box_minus_full')
        assert ball(u-H)<p<ball(v-L)
    assert abs(ball(num(r[14],'box'))-p)<A("5.1e-21")
    assert abs(ball(num(r[23],'box'))-p)<A("1e-28")
    pairs=t['pairs']
    assert len(pairs)==15 and len({frozenset([z['a'],z['b']]) for z in pairs})==15
    for name in ("0","inf","i","-i","1","-1"):
        row=[u for u in pairs if name in (u['a'],u['b'])]
        assert len(row)==5 and sum(int(d['paired']) for d in row)==1
        assert sum(R(d['green_over_log2']) for d in row)==R(19,16)
    assert sum(R(d['green_over_log2']) for d in pairs if int(d['paired']))==R(13,16)
    for d in pairs:
        assert d['green_over_log2']=={'adjacent':'3/16','opposite':'7/16'}[d['kind']]

def local(t):
    vals=[2*A.pi(),5/(4*A.pi()**2),A(3).zeta(),3*A(2).log()/4,2*A(2).sqrt()/3,A(2).sqrt()/3,A(1)/3]
    assert [d['name'] for d in t['units']]==['2pi','5/(4pi^2)','zeta(3)','phi_B','a','c','t']
    code=(BASE/'cover.c').read_text(encoding='utf8')
    for val,row in zip(vals,t['units']):
        enclose(row,'value',val)
        assert row['center_binary64'] in code and abs(ball(dyadic(row['center_binary64']))-val)<Q(1,2**50)
    assert t['period']['symplectic_matrix']==[[1,0,1,0],[0,1,0,0],[-1,0,0,0],[0,0,0,1]]
    assert t['period']['stabilizer_eigenvalues']==['i','-1','-i']
    assert len(t['hessian'])==18
    for mode in ('real','imag'):
        block={(int(d['i']),int(d['j'])):rg(d,'derivative') for d in t['hessian'] if d['block']==mode}
        for i in range(3):
            assert block[i,i][0]-sum(max(map(abs,block[i,j])) for j in range(3) if j!=i)>R(1,5)
            for j in range(3):
                assert block[i,j]==block[j,i]
    for d in t['critical']['imaginary_gradient']:
        a,b=rg(d,'value')
        assert a<=0<=b
    n=t['neighborhood']
    assert R(n['radius'])==R(1,1000) and n['finite_order']==24 and n['matrices']==64
    loss={d['indices']:rg(d,'loss')[1] for d in t['variation']}
    worst=max(sum(loss[''.join(sorted((i,j)))] for i in "123456") for j in "123456")
    assert worst<R(n['finite_row_loss_lt'])==R(18,1000)
    assert R(n['psd_margin'])-worst-6*R(n['tail_per_entry_lt'])>R(n['lower_hessian'])==R(3,100)
    ds={d['multi_index']:num(d,'finite') for d in t['derivatives']}
    assert list(ds)==['0']+[''.join(k) for j in (1,2,3) for k in combinations_with_replacement("123456",j)]
    assert max(abs(ds[x]) for x in '0123456')<R(1,10**15)
    assert len(t['vertices'])==64
    for row,signs in zip(t['vertices'],product((-1,1),repeat=6)):
        assert row['signs']==''.join('+' if j==1 else '-' for j in signs)
        def d(*q):return ds[''.join(map(str,sorted(i+1 for i in q)))]
        # Reconstruct the affine Hessian from rounded midpoints and recompute
        # the six LDL pivots by exact rational elimination. A crosscheck only.
        M=[[d(i,j)+sum(signs[k]*d(i,j,k) for k in range(6))/1000-int(i==j)*R(1,20)
             for j in range(6)] for i in range(6)]
        for i in range(6):
            x=M[i][i]
            lo,hi=rg(row,'pivot'+str(i+1))
            assert lo>0 and lo-R(1,10**16)<x<hi+R(1,10**16)
            for j in range(i+1,6):
                for k in range(i+1,6):
                    M[j][k]-=M[j][i]*M[i][k]/x

def stability(t):
    rows=t['stability']
    params=t['barrier']
    assert len(rows)==params['matrices']==448
    assert R(params['global_gap'])==2**-24 and R(params['local_metric'])==R(1,31)
    assert R(params['local_coordinate'])==R(9,134)
    assert R(params['determinant_cap'])==R(67,100)
    assert R(params['hessian_loss'])==R(19,1000)
    assert R(params['barrier_value'])==R(9,134000000)>R(params['global_gap'])
    assert R(params['metric_comparison'])==R(200,199)
    assert R(params['radius'])==R(1,1000) and params['tests']==7
    assert 'exact(0x1p-24)' in (BASE/'cover.c').read_text(encoding='utf8')
    # The inverse of Y*=sqrt(2)/3 * [[2,1],[1,2]] equals T/sqrt(2).
    T=[[2,-1],[-1,2]]
    def mat(i,j,k):
        return int((k==2 and i!=j) or i==j==k)
    G=[[sum(T[a][b]*mat(b,c,i)*T[c][d]*mat(d,a,j) for a,b,c,d in product(range(2),repeat=4))
                  *R(1,2) for j in range(3)] for i in range(3)]
    assert G==[[2,R(1,2),-2],[R(1,2),2,-2],[-2,-2,5]]
    ds={d['multi_index']:num(d,'finite') for d in t['derivatives']}
    def der(*q):return ds[''.join(map(str,sorted(i+1 for i in q)))]
    for l,signs in enumerate(product((-1,1),repeat=6)):
        H=[[der(i,j)+sum(signs[k]*der(i,j,k) for k in range(6))/1000-int(i==j)*R(19,1000)
             for j in range(6)] for i in range(6)]
        for a in range(7):
            d=rows[l*7+a]
            assert d['test']==['siegel','a','b','c','x','y','t'][a]
            assert d['signs']==''.join('+' if j==1 else '-' for j in signs)
            def penalty(i,j):
                if a==0:return G[i%3][j%3]*R(44,1000)*int(i//3==j//3)
                return R(9,100)*int(i==j==a-1)
            M=[[H[i][j]-penalty(i,j) for j in range(6)] for i in range(6)]
            for i in range(6):
                x=M[i][i]
                lo,hi=rg(d,'pivot'+str(i+1))
                assert lo>R(1,100) and lo-R(1,10**16)<x<hi+R(1,10**16)
                for j in range(i+1,6):
                    for k in range(i+1,6):
                        M[j][k]-=M[j][i]*M[i][k]/x

def covers(t):
    out=t['outer']
    assert [d['region'] for d in out]==['large','thin']
    assert [d['root'] for d in out]==["433/500,3/2,0,7,7,7/2","433/500,433/500,0,3/2,3/2,1/8"]
    assert [int(r['closed']) for r in out]==[730,1289]
    assert all(int(r['discarded'])==0 and 0<int(r['max_depth'])<66 for r in out)
    cl=t['closure']
    rr=t['cover']
    assert cl['unresolved']==0 and len(rr)==1+cl['max_depth']<=90
    names='empty reduction local value taylor phase'.split()
    sums={k:0 for k in names}
    leaves=R(0)
    for i,row in enumerate(rr):
        assert int(row['depth'])==i and leaves<1
        for k in names:
            m=int(row[k])
            assert m>=0
            leaves+=R(m,2**i)
            sums[k]+=m
    assert leaves==1 and sums==cl['by_rule']
    assert cl['nodes']==2*cl['leaves']-1 and sum(sums.values())==cl['leaves']
    assert all(sums[k]>0 for k in names[1:])
    tails=t['tails']
    assert len(tails)==17
    for j,row in enumerate(tails):
        assert int(row['order'])==j
        v=dyadic(row['value_tail'])
        h=dyadic(row['gradient_tail'])
        assert 0<v<h and (not j or v<v0 and h<h0)
        v0,h0=v,h
    assert dyadic(tails[0]['value_tail'])<R(331,1000)
    assert dyadic(tails[3]['value_tail'])<R(1581,10**6)
    keys=set()
    ex=t['examples']
    rr=t['rechecks']
    assert len(ex)==len(rr)>0
    counts=[0,0,0]
    for m,n in zip(ex,rr):
        key=(int(m['order']),int(m['rule']))
        assert key not in keys and 1<=key[1]<=3
        keys.add(key)
        assert all(m[k]==n[k] for k in ('order','rule','count'))
        count=int(m['count'])
        assert count>=1
        counts[key[1]-1]+=count
        for i in 'abcxyt':
            l,h,x,r=[dyadic(m[j+'_'+i]) for j in ('lo','hi','center','rad')]
            assert 0<r<R(252,1000) and 0<=x-l<r and 0<=h-x<r
        assert 8<=int(n['axis_order'])<=32
        a,b=rg(n,'binary_gap')
        assert 0<a<=dyadic(m['margin'])<=b
        assert rg(n,'direct_gap')[0]>0
        assert all(rg(n,k)[0]>=0 for k in ('tail','linear','quadratic'))
        rg(n,'center')
    assert counts==[sums[k] for k in names[3:]]

def main():
    assert __debug__
    t=load()
    ctx.prec=256
    for f in (special,local,stability,covers):
        f(t)
    mutations=[
        (special,'exact','low_speed_hi'),(special,'exact','phi_lo'),
        (special,'exact','long_time_lo'),(special,'bolza','bolza_phi_lo'),
        (special,'bolza','terms'),(special,'shells','partial_hi'),
        (special,'shells','tail_bound_lo'),(special,'shells','terms'),
        (special,'shells','even_c'),(special,'shells','odd_mc'),
        (special,'boxes','box_lo'),(special,'boxes','box_minus_full_hi'),
        (special,'slice','excess_hi'),(special,'slice','t'),
        (special,'pairs','paired'),(special,'pairs','green_over_log2'),
        (local,'units','center_binary64'),(local,'units','value_lo'),
        (local,'vertices','pivot3_hi'),(local,'vertices','signs'),
        (local,'variation','loss_hi'),(local,'derivatives','finite_hi'),
        (local,'hessian','derivative_lo'),(local,'neighborhood','radius'),
        (local,'neighborhood','lower_hessian'),(local,'period','symplectic_matrix'),
        (stability,'barrier','global_gap'),(stability,'barrier','local_coordinate'),
        (stability,'stability','pivot2_hi'),(stability,'stability','test'),
        (covers,'closure','nodes'),(covers,'closure','unresolved'),
        (covers,'outer','root'),(covers,'outer','closed'),(covers,'cover','taylor'),
        (covers,'cover','depth'),(covers,'tails','gradient_tail'),
        (covers,'examples','margin'),(covers,'examples','rad_c'),
        (covers,'rechecks','direct_gap_lo'),(covers,'rechecks','count')]
    failed=[]
    for f,name,k in mutations:
        z=deepcopy(t)
        row=z[name][0] if name in tables else z[name]
        old=row[k]
        if isinstance(old,str) and old.startswith(('0x','-0x')):
            row[k]=float(700).hex()
        elif k.startswith(('gradient_tail','value_tail')):
            row[k]=float(-1).hex()
        elif isinstance(old,str) and '.' in old:
            row[k]='700.'+'0'*len(old.split('.')[1])
        else:row[k]='700'
        if k=='gradient_tail':row[k]=float(-1).hex()
        try:f(z)
        except AssertionError:failed.append(name+'.'+k)
        else:raise AssertionError((name,k))
    record('audit',dict(rows={k:len(t[k]) for k in tables},rejected=failed,
           accepted_mutations=0,checked_json=list(meta)))
    print('Audited',sum(len(t[k]) for k in tables),'rows, rejected',len(failed),'mutations')
if __name__=='__main__':
    main()
