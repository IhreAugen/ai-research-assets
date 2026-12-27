"""Exact stationary-event checks. No third-party packages or random input."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import csv
from collections import defaultdict
import json
from pathlib import Path


def solve(A, B):
    """Gauss-Jordan on [A | B], using rational arithmetic."""
    n = len(A)
    M = [list(map(F, a+b)) for a, b in zip(A, B)]
    for i in range(n):
        j = next(j for j in range(i, n) if M[j][i])
        M[j], M[i] = M[i], M[j]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(n):
            if j != i and M[j][i]:
                M[j] = [x - M[j][i]*y for x, y in zip(M[j], M[i])]
    return [r[n:] for r in M]


def events(visible, hidden):
    """Edge (i,j,a,b) carries rates a forward and b backward. Row generator."""
    n = 1 + max(max(i, j) for i, j, _, _ in visible+hidden)
    Q = [[0]*n for _ in range(n)]
    for i, j, a, b in visible+hidden:
        assert a > 0 and b > 0 and i != j
        Q[i][i] -= a
        Q[j][j] -= b
        Q[i][j] += a
        Q[j][i] += b
    A = [list(row) for row in zip(*Q)]
    A[-1] = [1]*n
    pi = [r[0] for r in solve(A, [[0]]*(n-1)+[[1]])]
    assert sum(pi) == 1 and min(pi) > 0
    marks = [(s, t, w, z) for i, j, a, b in visible
             for s, t, w, z in ((i, j, a, 1), (j, i, b, -1))]
    flux = [pi[s]*w for s, t, w, z in marks]
    rho = [x/sum(flux) for x in flux]
    R = [[0]*len(marks) for _ in range(n)]
    for l, (s, t, w, z) in enumerate(marks):
        Q[s][t] -= w
        R[s][l] += w
    H = solve([[-x for x in row] for row in Q], R)
    P = [H[t] for s, t, w, z in marks]
    assert all(sum(row) == 1 and min(row) >= 0 for row in P)
    assert [sum(x*y for x, y in zip(rho, col)) for col in zip(*P)] == rho
    return rho, P


def law(rho, P, length):
    states = {(i, (-1)**i): x for i, x in enumerate(rho)}
    laws = []
    for _ in range(length):
        hist, nxt = defaultdict(F), defaultdict(F)
        for (i, j), x in states.items():
            hist[j] += x
            for k, w in enumerate(P[i]):
                if w:
                    nxt[k, j + (-1)**k] += x*w
        assert sum(hist.values()) == 1
        laws.append(hist)
        states = nxt
    return laws


def metrics(visible, hidden, length=7):
    rho, P = events(visible, hidden)
    laws = law(rho, P, length)
    p = laws[0][1]
    cov = laws[1][2]-p*p
    defect = laws[1][2]*(1-p)**2 - laws[1][-2]*p*p
    assert defect == (1-2*p)*cov
    bad = [(n, j, h[j]-h.get(-j, 0)*(p/(1-p))**j)
           for n, h in enumerate(laws, 1) for j in range(1, n+1)
           if h.get(j, 0) != h.get(-j, 0)*(p/(1-p))**j]
    return dict(p=p, C=cov, D=defect, first=bad[0] if bad else None,
                pmf=[dict(sorted(h.items())) for h in laws])


def twin(t):
    return [(0, 1, 3*t, t), (3, 0, 1, 3)], [
        (1, 2, 3, 1), (2, 0, 3, 1), (3, 4, 3, 1), (4, 0, 3, 1)]


def examples():
    ring = [(0, 1, 4, 1), (1, 2, 4, 1), (2, 0, 4, 1)]
    # Three terminals of K_{2,3} are not on any common simple cycle.
    leaves=[(0,5,2,2),(6,1,1,1),(2,7,3,3)]
    core=[(t,i,1+(t==4 and i==0),1) for t in (3,4) for i in (0,1,2)]
    core.append((0,5,3,3))
    core2=[(a,b,c*(1+(j==1)),d*(1+(j==1))) for j,(a,b,c,d) in enumerate(core)]
    return {
        "theta_tuned": (leaves,core), "theta_one_barrier": (leaves,core2),
        "cut": ([(0, 1, 4, 1), (0, 2, 1, 4)], [(1, 2, 4, 1)]),
        "two_ports": ([(0, 3, 2, 1), (4, 1, 1, 3)], ring),
        "twin": twin(1), "one_barrier": twin(2),
        "three_ports": ports(1, 1, 1, 1, (1, 1, 1), 2)
    }


def ports(a, b, c, h, back, j):
    v = [(0, 3, a, a), (4, 1, b, b), (2, 5, c, c)]
    ring = [(i, (i+1) % 3, w+j, w) for i, w in enumerate(back)]
    return v, ring+[(0, 6, 2*h, 2*h), (6, 3, 2*h, 2*h)]


def triple_check():
    """Compare seven-state exact paths with the independent 3x3 cofactor formula."""
    data = []
    for a, b, c, h in product((1, 3), repeat=4):
        for back, j in product(((1, 1, 1), (2, 4, 5), (5, 3, 2)), (0, 1, 2, 9)):
            v, z = ports(a, b, c, h, back, j)
            u = F(a*h, a+h)
            d = (a+u, b, c)
            out = [j+back[i]+back[i-1] for i in range(3)]
            tree = j*j+j*sum(back)+sum(back[i]*back[i-1] for i in range(3))
            det = d[0]*b*c+sum(out[i]*d[i-1]*d[i-2] for i in range(3))+sum(d)*tree
            pred = -u*b*c*j/(2*(a+b+c)*det)
            laws = metrics(v, z, 3)['pmf']
            assert laws[2][3]-laws[2][-3] == pred
            assert laws[2][1]-laws[2][-1] == -3*pred
            # Rational lower bound on log(1+j/w), hence on entropy per event.
            lower = sum(F(2*j, 2*w+j) for w in back)*F(j, 2*(a+b+c))
            assert lower >= 864*pred**2
            rev = [(s, t, y, x) for s, t, x, y in z]
            other = metrics(v, rev, 3)['pmf'][-1]
            assert all(other[-k] == p for k, p in laws[2].items())
            data.append([a, b, c, h, *back, j, pred, lower])
    with Path('ports.csv').open('w', newline='', encoding='ascii') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('a b c h v0 v1 v2 J Delta entropy_lower'.split())
        w.writerows(data)
    return len(data)


def small_graphs():
    """Labelled connected simple graphs on four vertices, two choices of relative sign."""
    vertices = tuple(range(4))
    all_edges = list(combinations(vertices, 2))
    cycles = []
    for size in (3, 4):
        for v in permutations(vertices, size):
            if v[0] == min(v) and v[1] < v[-1]:
                cycles.append(list(zip(v, v[1:]+v[:1])))
    rows = []
    for m in range(3, 7):
        for edges in combinations(all_edges, m):
            reached = {0}
            for _ in range(3):
                for i, j in edges:
                    if i in reached or j in reached:
                        reached.update((i, j))
            if len(reached) < 4:
                continue
            for pair in combinations(edges, 2):
                for sign in (1, -1):
                    s = {pair[0]: 1, pair[1]: sign}
                    for drive in (None, *edges):
                        # Single driven edge or equilibrium. Ratios are independent of barriers.
                        conflict = False
                        for cycle in cycles:
                            undirected = [tuple(sorted(x)) for x in cycle]
                            if drive in undirected and all(x in edges for x in undirected):
                                if sum(s.get((i, j), 0)-s.get((j, i), 0) for i, j in cycle):
                                    conflict = True
                        # Sample independent rational barriers at two settings.
                        mask = []
                        for barrier in ([1]*m, [2**i for i in range(m)]):
                            visible, hidden = [], []
                            for edge, t in zip(edges, barrier):
                                i, j = edge
                                x, y = t*(1+(drive == edge)), t
                                if s.get(edge) == -1:
                                    i, j, x, y = j, i, y, x
                                (visible if edge in s else hidden).append((i, j, x, y))
                            res = metrics(visible, hidden)
                            if not conflict:
                                assert res['p'] == F(1, 2) and res['first'] is None
                            mask.append(res['first'][0] if res['first'] else 0)
                        code = lambda e: ''.join(map(str, e)) if e else '-'
                        rows.append(['.'.join(map(code, edges)), *map(code, pair), sign,
                                     code(drive), int(conflict), *mask])
    with Path('graphs.csv').open('w', newline='', encoding='ascii') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('edges first second orientation driven conflict flat geometric'.split())
        w.writerows(rows)
    return dict(total=len(rows), robust=sum(not r[-3] for r in rows),
                conflict=sum(r[-3] for r in rows),
                missed_both=sum(r[-3] and not any(r[-2:]) for r in rows))


def det3(a):
    return sum(a[0][i]*(a[1][i-2]*a[2][i-1]-a[1][i-1]*a[2][i-2])
               for i in range(3))


def arms(labels,setting):
    """Five possible lists including terminal coincidences and parallel channels.

    Normalize every terminal weight to one. For internal endpoints we vary
    the equilibrium weights without changing conductances between settings.
    """
    vis=[]
    back=(2,4,5)
    j=3
    hid=[(i,(i+1)%3,j+back[i],back[i]) for i in range(3)]
    rows=[]
    losses=[]
    exposure=0
    n=3
    for i,code in enumerate(labels):
        w=(i+1)**2+1+setting*(2*i+3)
        h=1+2*i+setting*(i+2) if '0' in code else 0
        if code=='+-0':
            x=(i+1)**2+3+setting
            y=2*i+1+setting*(i+3)**2
            # Both endpoints are separate from the terminal.
            a,b=n,n+1
            n+=2
            pa,pb=i+2,2*i+3
            hid.extend([(i,a,x,F(x,pa)),(i,b,y,F(y,pb)),(a,b,F(h,pa),F(h,pb))])
            vis.append((a,b,F(w,pa),F(w,pb)))
            k=x*y+h*(x+y)
            den=2*k+w*(x+y)
            rows.append((1,F(w*(x-y),den),F(w*(x+y),den)))
            losses.append(F(w*den,(x+h+w)*(y+h+w)-h*h))
        else:
            # Coincident terminal and one endpoint.
            a,b=i,n
            n+=1
            pb=i+2
            if h:
                hid.append((a,b,h,F(h,pb)))
            vis.append((a,b,w,F(w,pb)) if code[0]=='+' else (b,a,F(w,pb),w))
            beta=F(w,2*h+w)
            rows.append((1,beta if code[0]=='+' else -beta,beta))
            losses.append(F(w*(2*h+w),h+w))
        exposure+=2*w
    M=[[0]*3 for _ in range(3)]
    for i in range(3):
        M[i][i]=losses[i]+j+back[i]+back[i-1]
        M[i][(i+1)%3]=-j-back[i]
        M[i][i-1]=-back[i-1]
    c=det3(rows)
    pred=j*losses[0]*losses[1]*losses[2]*c/(4*exposure*det3(M))
    return vis,hid,c,pred


def resolvent(v,h,u,z):
    """Exact sum of all count transforms for fixed u,z, directly on the mark chain."""
    rho,P=events(v,h)
    diag=[u*z**((-1)**i) for i in range(len(rho))]
    mat=[[int(i==k)-diag[i]*p for k,p in enumerate(row)] for i,row in enumerate(P)]
    f=solve(mat,[[x] for x in diag])
    return sum(x*y[0] for x,y in zip(rho,f))


def full_arm_factor(labels,setting,u,z):
    """Independent rational test of the full two-variable formula."""
    v,h,_,_=arms(labels,setting)
    m=(z+1/z)/2
    d=(z-1/z)/2
    Q=[[0]*3 for i in range(3)]
    for i,k,fw,bw in h[:3]:
        Q[i][i]+=fw
        Q[k][k]+=bw
        Q[i][k]-=fw
        Q[k][i]-=bw
    prod_k=F(1)
    rows=[]
    exposure=0
    for i,code in enumerate(labels):
        a,b,fw,bw=v[i]
        if code=='+-0':
            w=fw*(i+2)
            x=next(e[2] for e in h if e[:2]==(i,a))
            y=next(e[2] for e in h if e[:2]==(i,b))
            bypass=next(e[2] for e in h if e[:2]==(a,b))*(i+2)
            k=x*y+bypass*(x+y)
            den=2*k+w*(x+y)
            alpha=w*(x-y)/den
            beta=w*(x+y)/den
            cap=w*den/((x+bypass+w)*(y+bypass+w)-(bypass+w*u*z)*(bypass+w*u/z))
        else:
            w=F(fw if a==i else bw)
            bypass=next((e[2] for e in h if e[:2]==(i,max(a,b))),0)
            beta=w/(2*bypass+w)
            alpha=beta if a==i else -beta
            cap=w*(2*bypass+w)/(bypass+w)
        exposure+=2*w
        rows.append((1,alpha,beta))
        prod_k*=cap
        Q[i][i]+=cap*(1-(1-beta)*u*m-beta*u*u)
    theory=2*3*u**3*d**3*prod_k*det3(rows)/(exposure*det3(Q))
    measured=resolvent(v,h,u,z)-resolvent(v,h,u,1/z)
    assert measured==theory
    return measured


def branch_tests():
    data=[]
    choices=('+','-','+0','-0','+-0')
    for labels in product(choices,repeat=3):
        matching=any(all(x in group for x,group in zip(p,labels))
                     for p in permutations('+-0'))
        exposed=False
        for setting in range(3):
            v,h,det,pred=arms(labels,setting)
            r=metrics(v,h,length=5)
            delta=r['pmf'][2].get(3,F(0))-r['pmf'][2].get(-3,F(0))
            assert r['p']==F(1,2) and delta==pred
            assert (r['first'][0] if r['first'] else 0)==(3 if det else 0)
            exposed|=bool(delta)
            check=full_arm_factor(labels,setting,F(1,5),F(3,2))
            data.append([*labels,int(matching),setting,det,pred,delta,check])
        if not matching:
            assert not exposed
    with Path('branches.csv').open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('arm1 arm2 arm3 matching setting det prediction Delta transform_gap'.split())
        w.writerows(data)
    matched=set(tuple(r[:3]) for r in data if r[3])
    detected=set(tuple(r[:3]) for r in data if r[-2])
    assert detected<=matched
    return dict(total=len(data),classes=len(choices)**3,matching=len(matched),
                detected=len(detected),missed=[list(x) for x in sorted(matched-detected)],
                odds=dict(u="1/5",z="3/2"),exact_transform=True)


def paths(L,setting):
    """All path edges are visible, the triangle is invisible."""
    h=[(i,(i+1)%3,(3+i)*(1+i*setting),(1+i)*(1+i*setting)) for i in range(3)]
    v=[]
    first=3
    for i,n in enumerate((1,L,L+1)):
        a=i
        for j in range(1,n+1):
            step=(1 if j%2 else -1)*(-1 if j==n and i else 1)
            w=(j+i+1)**setting
            v.append((a,first,w,w) if step==1 else (first,a,w,w))
            a=first
            first+=1
    return v,h


def delay_tests():
    rows=[]
    for L,setting in product(range(2,11),range(2)):
        v,h=paths(L,setting)
        r=metrics(v,h,length=2*L+2)
        assert r['p']==F(1,2) and r['first'][0]==2*L+1
        pmf=r['pmf'][2*L]
        delta=pmf.get(3,0)-pmf.get(-3,0)
        assert delta and pmf.get(1,0)-pmf.get(-1,0)==-3*delta
        assert all(pmf.get(s,0)==pmf.get(-s,0) for s in pmf if abs(s)>3)
        p3=pmf.get(3,F(0))
        pm3=pmf.get(-3,F(0))
        if not setting:
            eps=F(1,100*(L+1)*4**L)
            assert delta==(-1)**(L+1)*eps and p3+pm3==30*eps
            rev=[(a,b,d,c) for a,b,c,d in h]
            inv=law(*events(v,rev),2*L+1)
            assert all(inv[n].get(-s,0)==p for n,hist in enumerate(r["pmf"][:-1])
                       for s,p in hist.items())
        rows.append([L,setting,len(v),2*L+5,r['first'][0],delta,-3*delta,p3,pm3])
    with Path('delay.csv').open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('L setting visible_channels incident_vertices first_failure gap3 gap1 p3 pm3'.split())
        w.writerows(rows)
    return dict(tests=len(rows),first_failure_min=rows[0][4],first_failure_max=rows[-1][4],
                reversed_pairs=len(rows)//2)


def cycle_polynomial(cycles,chosen):
    """Product of (1-u^length z^net) over remaining directed cycles."""
    p={(0,0):1}
    for cc in cycles:
        n=sum(abs(chosen[i][3]) for i in cc)
        s=sum(chosen[i][3] for i in cc)
        if not n:
            return {}
        q=defaultdict(int,p)
        for (k,a),f in p.items():
            q[k+n,a+s]-=f
        p={k:x for k,x in q.items() if x}
    return p


def coverings(v,h):
    """Use one outgoing channel at each vertex in each covering.

    Delete a boundary edge on the unique cycle of the first covering
    to obtain an oriented tree. The second boundary can precede a cycle.
    No determinant or hitting probability enters this enumeration.
    """
    from math import prod
    edges=v+h
    N=1+max(max(i,j) for i,j,a,b in edges)
    out=[[] for i in range(N)]
    for k,(i,j,a,b) in enumerate(edges):
        out[i].append((j,k,a,int(k<len(v))))
        out[j].append((i,k,b,-int(k<len(v))))

    first=[defaultdict(int) for _ in out]
    second=[defaultdict(int) for _ in out]
    denom=defaultdict(int)
    for choice in product(*out):
        rates=prod(x[2] for x in choice)
        mult=tuple(sorted(x[1] for x in choice))
        paths0=[]
        parts=[]
        cycles=set()
        for start in range(N):
            x=start
            path=[]
            while x not in path:
                path.append(x)
                x=choice[x][0]
            cc=frozenset(path[path.index(x):])
            paths0.append(path)
            parts.append(cc)
            cycles.add(cc)
        if len(cycles)==1:
            for j in next(iter(cycles)):
                i,_,_,mark=choice[j]
                if mark:
                    first[i][mult]+=rates
        plain=cycle_polynomial(cycles,choice)
        for (n,s),coef in plain.items():
            denom[mult,n,s]+=coef*rates
        for i,path in enumerate(paths0):
            other=cycle_polynomial(cycles-{parts[i]},choice)
            n=s=0
            for k in path:
                mark=choice[k][3]
                if mark:
                    remainder=other if k in parts[i] else plain
                    for (l,d),coef in remainder.items():
                        second[i][mult,n+l,s+d]+=rates*coef
                n+=abs(mark)
                s+=mark
    numerator=defaultdict(int)
    for i in range(N):
        for (b,n,s),coef in second[i].items():
            if coef:
                for a,p in first[i].items():
                    numerator[tuple(sorted(a+b)),n,s]+=p*coef
    return first,denom,numerator


def check_coverings():
    from math import prod
    cases=examples()
    cases.pop('one_barrier')
    # The one-barrier pair is already parameterized by the twin case.
    for L in [2,3]:
        cases['path'+str(L)]=paths(L,0)
    ring=examples()['two_ports'][1]
    cases['all_bridges']=([(0,3,1,1),(4,1,2,2),(2,5,3,3)],ring)
    cases['parallel_reversible']=([(0,1,1,2),(1,0,4,2),(1,2,3,1),
                                  (2,0,2,3)],[(0,2,6,4)])
    cases['gradient_square']=([(0,1,3,1),(1,2,5,1),(3,2,1,2),(0,3,3,4)],[])
    cases['gradient_hexagon']=([(0,1,3,1),(1,2,5,1),(2,3,2,4),
                                (4,3,1,2),(5,4,3,1),(0,5,3,4)],[])
    cases['shuffled_hexagon']=([(0,1,3,1),(2,1,5,1),(2,3,2,4),
                                (4,3,1,2),(4,5,3,1),(0,5,3,4)],[])
    results={}
    for name,(v,h) in cases.items():
        first,den,num=coverings(v,h)
        m=len({x for i,j,a,b in v for x in (i,j)})
        assert all(n<=m-1 and abs(s)<=n and not (s+n)%2
                   for (a,n,s),c in num.items() if c)
        symmetric=all(c==den.get((a,n,-s),0) for (a,n,s),c in den.items())
        assert symmetric==(name!='twin')
        bad=sorted((n,s,a,c-num.get((a,n,-s),0)) for (a,n,s),c in num.items()
                   if s>0 and c!=num.get((a,n,-s),0))
        # Include coefficients whose positive counterpart was absent.
        missing=sorted((n,-s,a,-c) for (a,n,s),c in num.items()
                       if s<0 and c and (a,n,-s) not in num)
        bad=sorted(bad+missing)
        if symmetric:
            assert all(n>=3 and all(a.count(e)<=(3 if e<len(v) else 2)
                                         for e in set(a)) for n,s,a,c in bad)
            witness=(bad[0] if bad else None)
            if name.startswith('path'):
                assert witness[0]==2*int(name[-1])+1
        else:
            witness=None
        for t in ([1]*len(v+h),[i+2 for i in range(len(v+h))]):
            def factor(a):
                return prod(t[e] for e in a)

            def test(p):
                return sum(c*factor(a)*u**n*z**s for (a,n,s),c in p.items() if c)

            E=[(i,j,a*b0,b*b0) for (i,j,a,b),b0 in zip(v+h,t)]
            V,H=E[:len(v)],E[len(v):]
            Z=sum(c*factor(a) for d in first for a,c in d.items())
            for u,z in [(F(1,5),F(3,2)),(F(2,9),F(4,7))]:
                assert test(num)==Z*test(den)*(1+resolvent(V,H,u,z)), (name,t,u,z)
            if symmetric:
                laws=law(*events(V,H),m+1)
                for n in range(1,m+2):
                    for s in range(1,n+1,2) if n%2 else range(2,n+1,2):
                        gap=laws[n-1].get(s,0)-laws[n-1].get(-s,0)
                        if not witness or n<witness[0]:
                            assert not gap
                        elif n==witness[0]:
                            dn=sum(c*factor(a) for k,r,a,c in bad if k==n and r==s)
                            d0=sum(c*factor(a) for (a,k,r),c in den.items() if not k)
                            assert dn==gap*Z*d0
        results[name]=dict(visible=v,hidden=h,incident=m,cycle_check=symmetric,
                           numerator_terms=sum(bool(c) for c in num.values()),
                           witness_terms=len(bad) if symmetric else None,
                           first_witness=witness)
    return results


if __name__ == "__main__":
    report = {}
    for key, pair in examples().items():
        out = metrics(*pair, length=11)
        print(key, {k: v for k, v in out.items() if k != "pmf"})
        assert (out['first'][0] if out['first'] else 0) == {
            'one_barrier': 2, 'three_ports': 3,'theta_one_barrier':3}.get(key, 0)
        report[key] = dict(visible=pair[0], hidden=pair[1], **out)
    assert report['one_barrier']['p'] == F(119, 220)
    assert report['three_ports']['first'][2] == F(1, 126)
    assert report['theta_one_barrier']['first'][2] == F(12,22313)
    report['triple_tests'] = triple_check()
    report['graph_tests'] = small_graphs()
    report['branch_tests'] = branch_tests()
    report['delay_tests'] = delay_tests()
    report['covering_tests'] = check_coverings()
    print(report['triple_tests'], report['graph_tests'])
    with Path('sweep.csv').open('w', encoding='ascii', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['t', 'p', 'C', 'D'])
        for i in range(1, 161):
            t = F(i, 20)
            r = metrics(*twin(t), length=2)
            H = 6*t**2+11*t+9
            B = 468*t**5+519*t**4+1222*t**3+754*t**2+954*t+243
            assert 1-2*r['p'] == -9*(t-1)/(2*H)
            assert r['C'] == -3*(4*t+9)*B/(16*H**2*(39*t**2+131*t+90))
            w.writerow([t, r['p'], r['C'], r['D']])
    Path('checks.json').write_text(json.dumps(report, default=str, indent=2)+'\n',
                                   encoding='ascii', newline='\n')
