"""Audit all endpoints from outward-rounded block sums without any shell values."""
from collections import defaultdict
from common import arb, ctx, Q, exact, fmt, interval, emit, read
from tails import thresholds, POINTS, TAUS, HORIZONS, LABELS, TILE, FINE

def curve_points(prefix):
    if prefix:
        return list(map(exact,['.18','.29','.39']))
    return thresholds()

def audit_blocks(prefix):
    ylist=curve_points(prefix)
    horizons=['120'] if prefix else list(map(str,HORIZONS))
    keys=[(s,pt) for s in horizons for pt in POINTS]
    rows=read(prefix+'grid')
    blocks=defaultdict(list)
    for b in read(prefix+'blocks'):
        blocks[b['tau'],b['point']].append(b)
    assert list(blocks)==keys==[(r['tau'],r['point']) for r in rows]
    results=read(prefix+'tails')
    costs={(r['tau'],r['point'],r['curve']):interval(r['lo'],r['hi']) for r in results}
    pairs={(r["tau"],r["point"],r["curve"]):(exact(r["lo"]),exact(r["hi"])) for r in results}
    assert len(costs)==len(results)==3*len(rows)
    out=[]
    for row in rows:
        t,pt=row['tau'],row['point']
        tau=exact(t)
        q=exact(row['tilt'])
        P,N,J=map(lambda k:int(row[k]),['period','coarse','retained'])
        assert 120<=tau<=600 and q>exact('.25') and N==(16 if prefix else 4)*P
        assert 1<q*P and P<tau and N<=J<FINE and J%P==0
        assert exact(row['fixed_point_error'])<exact('1e-11')
        assert exact(row['inverse_norm'])<exact('.59')
        assert exact(row['gram_distance'])<exact('.3')
        assert exact(row['half_gap_min'])>exact('.0001')
        table=blocks[t,pt]
        for k,b in enumerate(table):
            assert int(b['first'])==k*TILE and int(b['last'])==min((k+1)*TILE,J)-1
        assert int(table[-1]['last'])==J-1
        y=ylist[POINTS.index(pt)]
        assert y*tau<P and 0<y<exact('.4')
        # Independent MGF at b=tau/4, without rationalizing 1-sqrt(3)/2.
        ext=(1+2/arb(3).sqrt())/2*((2-arb(3).sqrt())*tau**2*y-tau*P/4).exp()
        uncomputed=exact(row['uncomputed'])
        assert uncomputed<(-exact('.09')*tau-29).exp()
        for name in LABELS:
            # Exact decimal sums, then one conversion to an outward interval.
            f=name=='entropy'
            W=exact(row['weight_retained' if f else 'weight_coarse'])
            assert 0<W<1000
            slow=20*W*ext*((q+1/tau)*P).exp() if name!='activity' else 0
            extra=W*1000*(q*P-tau+P/tau).exp()+slow+f*uncomputed
            def total(e,s):
                field=name+'_'+e+'_'+s
                return exact(sum(Q(block[field]) for block in table))
            prob1=total('minorant','lo')-1/((q*P).exp()-1)-extra
            prob2=total('majorant','hi')+extra+(name!='activity')*ext
            assert prob1>0 and prob2<1
            d0=-prob2.log()/tau
            d1=-prob1.log()/tau
            lo,hi=pairs[t,pt,name]
            assert d0<d1 and abs(lo-d0)<arb('5e-16') and abs(hi-d1)<arb('5e-16')
            out.append([prefix.strip("_") or 'original',t,pt,name,len(table),fmt(d0,17)[0],fmt(d1,17)[1]])
    return costs,out

def chords(prefix,costs):
    x,m,y=curve_points(prefix)
    p=(m-x)/(y-x)
    rows=read(prefix+'chords')
    assert len(rows)==len(costs)//3
    signs={}
    for r in rows:
        t=r['tau']; name=r['curve']
        a,b,c=[costs[t,pt,name] for pt in POINTS]
        v=b-(1-p)*a-p*c
        w=interval(r['lo'],r['hi'])
        assert v.overlaps(w)
        assert abs(v.lower()-w.lower())<arb('1e-10') and abs(v.upper()-w.upper())<arb('1e-10')
        if prefix: assert w>0
        elif Q(t).denominator==1:
            if t=='120': assert w<0
            else: assert w>0
        elif name=='entropy':
            if t=='150.0480975': assert w>0
            else: assert w<0
        signs[t,name]=w
    assert len(signs)==len(rows)
    return signs

def comparison(cc):
    # The shell diagnostics are first read here.
    from reference import ROWS
    assert len(ROWS)==27
    out=[]
    ys=thresholds()
    for j,line in enumerate(ROWS):
        t,y,reported,shell,inv=line.split()
        assert int(t)==TAUS[j//3] and abs(exact(y)-ys[j%3])<arb('2e-16')
        pt=POINTS[j%3]
        d=exact(reported)-cc[t,pt,'entropy']
        out.append([t,pt,reported,shell,inv]+fmt(d,17)+fmt(abs(d)/exact(shell),10))
    emit('comparison',['tau','point','reported','shell_shift','inversion_shift',
                  'reported_minus_smooth_lo','reported_minus_smooth_hi',
                  'abs_ratio_lo','abs_ratio_hi'],out)

def main():
    ctx.prec=232;ctx.cap=9
    data=[]
    for prefix in ('early_',''):
        cc,rr=audit_blocks(prefix)
        data.extend(rr)
        signs=chords(prefix,cc)
    emit('recheck',['thresholds','tau','point','curve','blocks','lo','hi'],data)
    comparison(cc)

if __name__=='__main__':
    main()
