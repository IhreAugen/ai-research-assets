"""Rational LP of the finite-envelope theorem and exact small primal/dual examples.

full_program streams all columns of the mathematical hierarchy. Even n=2 is
prohibitively large. By default only labelled restrictions are solved, with
SciPy used for basis discovery, then exact rational arithmetic for validation.
"""
from fractions import Fraction as Q
from itertools import product
from math import tanh, cosh, cos, ceil
from flint import arb as T, ctx
import csv
import json
ctx.prec=256

def ball(q):
    return T(str(q))

def rational(v,h):
    # The dyadic midpoint is rounded on a finer rational grid.
    y=Q(str(v.mid().fmpq()))
    a=round(16*y/h)*h/16
    assert abs(v-ball(a))<ball(h)
    return a

def prototype_count(n):
    from math import isqrt
    d=sum(2*isqrt(n**4-j*j)+1 for j in range(-n*n,n*n+1))
    return d**(n*n)

def all_words(n):
    pts=[(i,j) for i in range(-n*n,n*n+1) for j in range(-n*n,n*n+1)
         if i*i+j*j<=n**4]
    return product(pts, repeat=n*n)

def bias_grid(n):
    for j in range(n**12-n**4+1):
        yield Q(j,n**12)

def word(v,n):
    assert len(v)==n*n
    for a,b in v:
        assert isinstance(a,int) and isinstance(b,int) and a*a+b*b<=n**4
    return tuple((Q(a,n*n),Q(b,n*n)) for a,b in v)

def coefficients(n):
    h=Q(1,n**4)
    freq=[T(k)/n for k in range(n*n)]
    wt=[2*((y+T(1)/n).atan()-y.atan())/T.pi() for y in freq]
    def vertex(v):
        values=word(v,n)
        return rational(sum(w*ball(2*a-a*a-b*b) for w,(a,b) in zip(wt,values)),h)
    def edge(v,z,p):
        assert 0<=p<=1-Q(1,n**8) and (p*n**12).denominator==1
        t=ball(p).atanh()
        cost=T(0)
        for (a,b),(c,d),y,w in zip(word(v,n),word(z,n),freq,wt):
            cross=(y*t).cos()*ball(a*c+b*d)-(y*t).sin()*ball(a*d-b*c)
            diag=ball(((1+p)*(a*a+b*b)+(1-p)*(c*c+d*d))/2)
            cost+=w*(diag-cross/t.cosh())
        return rational(cost,h),rational(2*ball(p)*t,h)
    return vertex,edge

def full_program(n,m,s):
    """Lazy exact specification by columns. Row types and RHS in constraints().
    No full-size allocation. Entries are yielded in the order of labels.
    """
    assert n>=2 and isinstance(m,Q) and isinstance(s,Q) and m*(1+s)>1 and m<1
    vn,en=coefficients(n)
    for i,v in enumerate(all_words(n)):
        yield ('mass',i,v,vn(v))
    for i,v in enumerate(all_words(n)):
        for j,z in enumerate(all_words(n)):
            for p in bias_grid(n):
                cost,ent=en(v,z,p)
                yield ('traffic',i,j,p,-cost,ent)

def errors(n,m,s):
    q=n-1
    h=Q(1,n**4)
    em=Q(1,n)+Q(2*q,n**8)
    es=6*q*h
    eps=h+max(em+(1+4*q)*h,es+2*q*h)
    r=(1+2*q)*h
    D=Q(2,n)+2*(1+2*q)*h+7*q*h+2*q*(1+n)*h+r
    ml=(m+1/(1+s))/2
    sl=(s+1/ml-1)/2
    delta=min(m-ml,s-sl)
    assert delta>0
    beta=eps/(eps+delta)
    return em,es,r,D,beta

def constraints(n,m,s,d,edges):
    """Yield equality and upper rows for any finite list of LP columns.

    Mass variables first. Each edge tuple has (source,target,p,objective,E).
    Remove one redundant conservation equation.
    """
    q=n-1
    em,es,*_=errors(n,m,s)
    size=d+len(edges)
    yield '=', 'mass',[Q(1)]*d+[Q(0)]*len(edges),Q(1)
    for i in range(d-1):
        row=[Q(0)]*d+[p*((j==i)-(k==i)) for j,k,p,_,_ in edges]
        if any(row):
            yield '=',f'net_{i}',row,Q(0)
    for i in range(d):
        row=[Q(0)]*size
        row[i]=Q(-2*q)
        for c,(j,k,p,_,_) in enumerate(edges,d):
            row[c]=((1+p)*(j==i)+(1-p)*(k==i))/2
        yield '<',f'rate_{i}',row,Q(0)
    yield '<','entropy',[Q(0)]*d+[e[-1] for e in edges],s+es
    for key in product(range(n*n+1),repeat=d):
        u=[Q(k,n*n) for k in key]
        row=[v*(2-v) for v in u]
        row+=[-((1+p)*u[i]-(1-p)*u[j])**2/2 for i,j,p,_,_ in edges]
        yield '<','u_'+'_'.join(map(str,key)),row,m+em

def ring_word(n,x,z):
    p=tanh(z)
    values=[]
    for k in range(n*n):
        f=1/(1+(1-cos(k*z/n)/cosh(z))/(x*p*p))
        values.append((int(n*n*f),0))
    return tuple(values)

def instance(n,m,s,words,labels):
    vn,en=coefficients(n)
    edges=[]
    for i,j,p in labels:
        c,e=en(words[i],words[j],p)
        edges.append((i,j,p,-c,e))
    obj=[vn(v) for v in words]+[e[3] for e in edges]
    rows=list(constraints(n,m,s,len(words),edges))
    return obj,rows

def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b) if x and y),Q(0))

def sqsolve(a,b):
    # Gauss-Jordan over fractions for a nonsingular square basis.
    assert len(a)==len(b) and all(len(row)==len(b) for row in a)
    mat=[list(row)+[y] for row,y in zip(a,b)]
    for j in range(len(b)):
        pivot=next(i for i in range(j,len(b)) if mat[i][j])
        mat[j],mat[pivot]=mat[pivot],mat[j]
        c=mat[j][j]
        mat[j]=[v/c for v in mat[j]]
        for i,row in enumerate(mat):
            if i==j or not row[j]:
                continue
            mat[i]=[v-row[j]*w for v,w in zip(row,mat[j])]
    return [row[-1] for row in mat]

def basis(obj,rows):
    import numpy as np
    from scipy.optimize import linprog
    eq=[i for i,r in enumerate(rows) if r[0]=='=']
    le=[i for i,r in enumerate(rows) if r[0]=='<']
    def get(idx,j):
        return np.array([rows[i][j] for i in idx],dtype=float)
    ans=linprog(-np.array(obj,float),A_ub=get(le,2),b_ub=get(le,3),
       A_eq=get(eq,2),b_eq=get(eq,3),method='highs-ds',
       options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not ans.success:
        raise ArithmeticError(ans.message)
    cols=[i for i,x in enumerate(ans.x) if x>1.e-8]
    active=[i for i,x in zip(eq+le, list(ans.eqlin.marginals)+list(ans.ineqlin.marginals))
            if abs(x)>1e-9]
    # Empty sites cause degeneracy. Complete a zero-reduced-cost basis over Q.
    import sympy as sp
    tight=cols+[j for j,c in enumerate(ans.lower.marginals) if j not in cols and abs(c)<1.e-8]
    all_tight=sp.Matrix([[rows[i][2][j] for j in tight] for i in active])
    pivots=all_tight.rref()[1]
    full=[tight[j] for j in pivots]
    if len(active)!=len(full) or not set(cols)<=set(full):
        raise ArithmeticError(('degenerate basis',active,cols,full,ans.fun))
    cols=full
    A=[[rows[i][2][j] for j in cols] for i in active]
    sol=sqsolve(A,[rows[i][-1] for i in active])
    dual=sqsolve(list(zip(*A)),[obj[j] for j in cols])
    return dict(zip(cols,sol)),{rows[i][1]:y for i,y in zip(active,dual)}

def validate(obj,rows,pr,du):
    x=[pr.get(j,Q(0)) for j in range(len(obj))]
    assert all(v>=0 for v in x) and set(pr)<=set(range(len(obj)))
    assert set(du)<={r[1] for r in rows}
    slack=[-v for v in obj]
    bound=Q(0)
    for typ,key,a,b in rows:
        val=dot(a,x)
        y=du.get(key,Q(0))
        assert val==b if typ=='=' else (val<=b and y>=0)
        if y:
            slack=[v+y*w for v,w in zip(slack,a)]
            bound+=y*b
    assert min(slack)>=0 and dot(obj,x)==bound
    return bound

def demo(n,m,s,d):
    words=[ring_word(n,x,t) for x,t in [(2.,1.2),(.4,.7),(6.,.4)][:d]]
    pset=[Q(round(Q(j*n**12,16)),n**12) for j in (0,3,7,11,13,14,15)]
    labels=[(i,j,p) for i,j,p in product(range(d),range(d),pset)
            if p or i<j]
    obj,rows=instance(n,m,s,words,labels)
    x,y=basis(obj,rows)
    value=validate(obj,rows,x,y)
    *_,r,D,beta=errors(n,m,s)
    lower=max(Q(0),(1-beta)*(value-r-Q(1,n)))
    return {'scope':'restricted columns. Only a lower bound on the global ceiling',
            'n':n,'m':str(m),'s':str(s),'words':words,
            'labels':[(i,j,str(p)) for i,j,p in labels],
            'columns':len(obj),'rows':len(rows),'primal':{str(j):str(v) for j,v in x.items()},
            'dual':{i:str(v) for i,v in y.items()},'value':str(value),
            'global_lower_b':str(lower)}

def replay(r):
    n,m,s=r['n'],Q(r['m']),Q(r['s'])
    obj,rows=instance(n,m,s,r['words'],[(i,j,Q(p)) for i,j,p in r['labels']])
    x={int(j):Q(v) for j,v in r['primal'].items()}
    y={i:Q(v) for i,v in r['dual'].items()}
    assert r['columns']==len(obj) and r['rows']==len(rows)
    val=validate(obj,rows,x,y)
    *_,rho,D,beta=errors(n,m,s)
    assert val==Q(r['value']) and max(0,(1-beta)*(val-rho-Q(1,n)))==Q(r['global_lower_b'])

def run():
    assert prototype_count(2)==49**4
    assert next(full_program(2,Q(1,2),Q(2)))[0]=='mass'
    demos=[demo(n,Q(1,2),Q(2),d) for n,d in ((3,2),(4,2),(6,2),(10,2),(16,1),(24,1))]
    with open('programs.json','w',encoding='utf8',newline='\n') as f:
        json.dump(demos,f,indent=1)
        f.write('\n')
    with open('programs.json',encoding='utf8') as f:
        for ex in json.load(f):
            replay(ex)
            print(ex['n'],ex['rows'],ex['columns'],float(Q(ex['value'])),float(Q(ex['global_lower_b'])))
    with open('modulus.csv','w',newline='',encoding='utf8') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['m','s','n','clock','entropy','objective','upper_loss','beta','width'])
        for m,s in ((Q(1,2),Q(2)),(Q(1,3),Q(4)),(Q(1,3),Q(21,10))):
            for j in range(1,26):
                n=2**j
                a,b,r,D,beta=errors(n,m,s)
                w.writerow((m,s,n,a,b,r,D,beta,D+r+Q(1,n)+beta))
if __name__=='__main__':
    run()
