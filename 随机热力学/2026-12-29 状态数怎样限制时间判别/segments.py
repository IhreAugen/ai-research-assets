"""Second projection algorithm: residual Green cost over open intervals.
Checks every half-line optimum with a free origin, permits at most 24 more
knots, then checks all allocations to the two half-lines.
"""
from fractions import Fraction as Q
from flint import arb as A,ctx
import json
from recheck import table,check,a
from convolution import law
ctx.prec=304

def run(lattice,half):
    t,r,m=law(lattice)
    t=[A(0)]+t
    p=[A(0)]+[u/(2*z.cosh()) for u,z in zip(r,t[1:])]
    n=len(t)
    assert n==576
    # Conditional residual if a block is cut at i,j. Its kernel is
    # 2 sinh(t_s-t_i) sinh(t_j-t_u) / sinh(t_j-t_i) for s<=u between.
    H=[(A(k)/1024).sinh() for k in range(1259)]
    V=[(-A(k)/1024).exp() for k in range(1259)]
    index=[0]+list(range(684,1259))
    cost=[[None]*j for j in range(n)]
    tail=[]
    # Prefix sums allow direct summation of pair products per interval.
    for i in range(n):
        u=A(0)
        e=A(0)
        g=A(0)
        for j in range(i+1,n):
            d=index[j]-index[i]
            cost[j][i]=2*(e-g*V[d]/H[d])
            h=H[d]*p[j]
            v=p[j]*(2*u+h)
            e+=v*V[d]
            g+=v*H[d]
            u+=h
        tail.append(2*e)
    prev=[A(0)]+[A(2)]*(n-1)
    got=[tail[0]]
    for k in range(1,25):
        cur=[A(2)]*n
        top=A(2)
        for j in range(k,n):
            best=A(2)
            for i in range(k-1,j):
                best=best.min(prev[i]+cost[j][i])
            cur[j]=best
            top=top.min(best+tail[j])
        got.append(top)
        prev=cur
    assert len(got)==len(half)
    for i,(q,row) in enumerate(zip(got,half)):
        assert i==int(row['knots'])
        check(q,row['squared_error_lo'],row['squared_error_hi'])
        assert Q(row['squared_error_hi'])-Q(row['squared_error_lo'])<Q('1e-27')
    return got,1+2*sum(p)

def bounds(E,A0,proj,rows,cv):
    x=A(4)
    h=(x*A0)**2/((-1-x*A0)+(x*A0).exp())
    factor=x**2/(x*A0).exp()/(2*x+h)
    for key,y in [('A',A0),('c',h),('factor',factor)]:
        check(y,*proj[key])
    assert len(rows)==23
    for i,row in enumerate(rows):
        d=i+2
        assert d==int(row['d'])==int(row['N'])-1
        cost=E[0]+E[d]
        for j in range(d+1):
            cost=cost.min(E[j]+E[d-j])
        assert a(row['local_sq_lo'])<cost
        assert a(row['correction_lo'])<factor*cost
        n=a(cv['tangent_floor'][0])+factor*cost
        assert a(row['error_percent_lower'])<50*n<a(row['error_percent_lower'])+a('3e-10')
        assert n>a(cv['overlap'][1])
    return True

def main():
    g,A0=run(table('lattice'),table('halfline'))
    with open('projection.json',encoding='utf8') as f:
        p=json.load(f)
    with open('convolution.json',encoding='utf8') as f:
        cv=json.load(f)
    rows=table('penalty')
    bounds(g,A0,p,rows,cv)
    data=dict(precision=ctx.prec,knots_checked=len(g),states_checked=len(rows),
              halfline=[[str(e.lower().fmpq()),str(e.upper().fmpq())] for e in g])
    with open('segments.json','w',encoding='utf8',newline='\n') as f:
        json.dump(data,f,indent=1)
        f.write('\n')
    print('Checked',len(g),'half-line costs,',len(rows),'finite-site bounds')
if __name__=='__main__':
    main()
