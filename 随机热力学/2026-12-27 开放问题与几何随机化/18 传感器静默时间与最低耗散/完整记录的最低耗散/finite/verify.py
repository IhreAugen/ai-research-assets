"""CPU verification for the finite-state binary-sensor manuscript.

Python 3.11+ and SymPy are required. Add --plot for PDF/PNG (Matplotlib).
All paths are relative to this script. No downloads, GPU or external solver.
The exact witness uses rational rates, stationary flows, and rational enclosures
for logarithms. Limiting examples and phase curves serve as illustrations.
"""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from math import atanh, comb, isclose, sqrt
from pathlib import Path
from collections import defaultdict
import argparse
import json

ROOT = Path(__file__).resolve().parent
ONE = Q(1)


def mv(matrix, vector):
    return [sum(u*v for u, v in zip(row, vector)) for row in matrix]


def phi(x, d, g):
    return (x - 1 - d)**2 - 2*(g-d)*(x-1)


def complete_weights(x, middle):
    left, high = x[0], x[-1]
    h = (1-left - sum(p*(a-left) for a,p in zip(x[1:-1], middle))) / (high-left)
    return [1-sum(middle)-h, *middle, h]


def network(d,g,x,p,q):
    """x sorted in + side. The - side uses the same indices in reverse order."""
    n = len(x)
    assert 0 < d < min(1,g)
    y = [(1-d*d)/v for v in x]
    assert all(x[i] < x[i+1] for i in range(n-1))
    assert min(p+q)>0 and sum(p)==sum(q)==1
    assert sum(s*t for s,t in zip(p,x))==sum(s*t for s,t in zip(q,y))==1
    stationary = [u/2 for u in p+q]
    gen = [[Q(0)]*(2*n) for _ in range(2*n)]
    for i in range(n):
        gen[i][i+n],gen[i+n][i]=x[i],y[i]
    for offset,loc,other,u,v,order in (
        (0,x,y,p,q,list(range(n))),
        (n,y,x,q,p,list(reversed(range(n))))):
        for k in range(n-1):
            i,j = order[k:k+2]
            right=order[k+1:]
            J=sum(u[l]*loc[l]-v[l]*other[l] for l in right)
            Z=sum(loc[l]*(u[l]*loc[l]-v[l]*other[l])-u[l]*phi(loc[l],d,g) for l in right)
            A=(Z-loc[i]*J)/(loc[j]-loc[i])
            B=(Z-loc[j]*J)/(loc[j]-loc[i])
            assert A>0 and B>0
            gen[offset+i][offset+j]=A/u[i]
            gen[offset+j][offset+i]=B/u[j]
    for i in range(2*n):
        gen[i][i]=-sum(gen[i])
    zero=[Q(0)]*(2*n)
    assert mv(gen,[1]*(2*n))==zero
    assert mv(list(zip(*gen)),stationary)==zero
    rates=x+y
    assert mv(gen,rates)==[2*(1+g)*(1-c) for c in rates]
    visible=[[z if (i//n)!=(j//n) else 0 for j,z in enumerate(row)] for i,row in enumerate(gen)]
    assert mv(visible,[1]*(2*n))==rates
    assert mv(visible,rates)==[1-d*d]*(2*n)
    edges=[]
    for i in range(2*n):
        for j in range(i+1,2*n):
            f,r=stationary[i]*gen[i][j],stationary[j]*gen[j][i]
            assert (f==0)==(r==0)
            if f and f!=r:
                edges.append((abs(f-r),max(f,r)/min(f,r)))
    return gen,stationary,edges


def log_box(t,n=24):
    """Lower and upper bounds for log of rational t >=1 by binary reduction."""
    assert t>=1
    k=0
    while t>2:
        t=t/2
        k+=1
    def unit(u):
        z=(u-1)/(u+1)
        l=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
        return l,l+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    a,b=unit(t)
    l,r=unit(Q(2))
    return a+k*l,b+k*r


def cost_dec(edges):
    with localcontext() as ctx:
        ctx.prec=55
        def val(q):
            return D(q.numerator)/D(q.denominator)
        return sum(val(j)*val(t).ln() for j,t in edges)


def four_edges(d,g):
    return [(d,(1+d)*(g+d)/((1-d)*(g-d)))]


def exact_noisy():
    d,g=Q(3,5),Q(11,5)
    x=[Q(2,5),Q(31,20),Q(202,125)]
    y=[(1-d*d)/v for v in x]
    p=complete_weights(x,[Q(1,8)])
    q=complete_weights(y,[Q(31,250)])
    gen,pi,edges=network(d,g,x,p,q)
    E4=four_edges(d,g)
    def bound(rows,k):
        return sum(j*log_box(t)[k] for j,t in rows)
    low=bound(E4,0)-bound(edges,1)
    high=bound(E4,1)-bound(edges,0)
    assert Q(26850,10**10)<low<=high<Q(26851,10**10)
    eta2=Q(3,4)
    assert d==eta2/(2-eta2) and g==1+2*d
    return dict(d=d,g=g,x=x,p=p,q=q,stationary=pi,generator=gen,
                four=cost_dec(E4),six=cost_dec(edges),saving_bounds=[(low*10**15//1)/10**15,-((-high*10**15)//1)/10**15])


def ladder(d,g,weights):
    """Rational finite examples with the inequalities of the bounded-cost proof."""
    n=len(weights)
    assert all(16*weights[i+1]<=weights[i] for i in range(n-1))
    offsets=[d*weights[i+1]/(128*weights[i]) for i in range(n-1)]+[Q(0)]
    assert all(16*offsets[i+1]<=offsets[i] for i in range(n-1))
    b=[1+d-t for t in offsets]
    a=[(1-d*d)/z for z in b]
    w=[z/sum(weights) for z in weights]
    t=sum((1-z)*s for z,s in zip(a,w))/sum((u-v)*s for u,v,s in zip(b,a,w))
    x=a[::-1]+b
    p=[(1-t)*z for z in w[::-1]]+[t*z for z in w]
    return network(d,g,x,p,p[::-1])[2]


def collision_cases():
    d=Q(3,5)
    out=[]
    for k in (10,30,100,300):
        eps=Q(1,10**k)
        g=d+eps
        four=cost_dec(four_edges(d,g))
        delta=Q(1,k)
        eta=Q(1,k)
        a,b=1-d,1+d
        x=[a,b-delta,b]
        y=[(1-d*d)/v for v in x]
        t=Q(1,4)
        p=complete_weights(x,[(d+a*t-eta)/b])
        q=complete_weights(y,[t])
        six=cost_dec(network(d,g,x,p,q)[2])
        eight=cost_dec(ladder(d,g,[ONE,Q(1,2*k)]))
        twelve=cost_dec(ladder(d,g,[ONE,Q(1,16),Q(1,16**3)]))
        out.append(dict(minus_log10_eps=k,four=float(four),six=float(six),eight=float(eight),
                        twelve=float(twelve),six_over_four=float(six/four),
                        eight_over_four=float(eight/four)))
    assert out[-1]['six_over_four']<.55 and out[-1]['eight_over_four']<.06
    return out

def polynomial_certificate():
    import sympy as S
    d,q,tau,y,xi,z0 = S.symbols('d q tau y xi z0')
    a,b=1-d,1+d
    K=b*(q+a*tau)
    N=2*d*d+2*d*(2*d+q)*y+(2*d*d+(3*d+1)*q)*y*y+K*y**3
    R=(1+y)*S.diff(N,y)-2*N
    P=R+2*a*(q+(q+b*tau)*y)
    poly=S.Poly(S.expand(2*a*b*(1+y)**2*R*R-N*(P-R)*(P+R)),y)
    assert poly.degree()==8 and poly.nth(0)==0
    stats=[]
    for i in range(1,9):
        C=S.cancel(poly.nth(i).subs(tau,xi*q)/(a*b*q*q))
        terms=S.Poly(C.subs(q,2-2*d*xi-z0),d,xi,z0)
        I=max(k+l for k,l,_ in terms.monoms())
        J=max(l for _,l,_ in terms.monoms())
        table=defaultdict(int)
        for (k,l,p),value in terms.terms():
            assert value.is_integer
            for r in range(k+l,I+1):
                for t in range(l,J+1):
                    table[r,t,p]+=int(value)*comb(I-k-l,r-k-l)*comb(J-l,t-l)*2**(J-l)
        assert min(table.values())>=0
        stats.append((sum(v>0 for v in table.values()),sum(table.values())))
    expected=[(1,8),(36,29544),(60,728944),(64,1246392),
              (100,20467592),(100,12669080),(100,4404360),(21,5202)]
    assert stats==expected
    return stats


def algebra():
    """Independent checks of the interior identities and exterior continuation."""
    import sympy as S
    d,g,c,A,y=S.symbols("d g c A y")
    h=1+g
    s2=1-d*d
    W=g*g-d*d
    a=1-d
    b=1+d
    m=s2*(A/d-g/W)
    B=m*m+4*d*d*h*(g+d*d)/W**2
    J1=1-m*m/s2-d*d*(h*h-s2)/W**2
    def eq(u,v):
        assert S.expand(S.together(u-v).as_numer_denom()[0])==0
    eq(s2*J1,1-B+d*d*h*h*(3*d*d-g*g+2*g)/W**2)
    z2=c*c-s2
    D=h*h+s2-2*h*c
    C=1/s2+A/d
    F=C*c-1-A/d-(c-1)*(h-c)/D
    L=c-s2*A/d+s2*(h-c)/D
    J=1-s2*(A/d-(h-c)/D)**2-z2*(h*h-s2)/D**2
    eq(z2-s2*F,(c-1)*L)
    eq(S.diff(F,c).subs(c,1),(1+m)/s2)
    eq(S.diff(F,c,2),-2*W*(h*h-s2)/D**3)
    eq(S.diff(J,c),-2*(h*h-s2)*(L+2*h*z2/D)/D**2)
    eq(S.diff(F,c)*L-F*S.diff(L,c),J)
    zGp=c*(C+(c-1)/D)+z2*S.diff((c-1)/D,c)-(h*c-s2)/D
    eq(zGp,c*S.diff(F,c)+2*h*(c-1)*(h*c-s2)/D**2)

    # Work with actual constant extrapolations. A/d is an independent symbol.
    def field(x,e):
        dz=x-e
        t=1/(h-e)
        w=t+dz*t**2
        L0=dz*t-dz**2*t**2/2
        Z=((x-h)**2-W)*w/x-2*A/d*(1-s2/x)
        return Z,L0
    X,V=field(b*(1+y),b)
    Y,T=field(a/(1+y),a)
    q=1+m
    tau=2*d*h*(g+d*d)/W**2
    K=b*(q+a*tau)
    L=s2*b*b/(2*(g-d)**2)
    N=2*d*d+2*d*(2*d+q)*y+(2*d*d+(3*d+1)*q)*y**2+K*y**3+L*y**4
    R0=(1+y)*S.diff(N,y)-2*N
    P0=R0+2*a*(q+(q+b*tau)*y)-2*L*y**3*(2+y)
    eq((X+Y)/2,N/(s2*(1+y)**2))
    eq(S.diff((Y-X)/2+T-V,y),P0/(s2*(1+y)**3))
    # Power series of the exact threshold at weak driving.
    at=sum(d**(2*i)*(1+g**(-2*i-1))/(2*i+1) for i in range(4))
    series=S.expand(s2**2*(W*at-g)**2-W**2+4*d*d*h*(g+d*d))
    eq(series.coeff(d,2),-4*g*(g-2)*h**2/3)
    eq(series.coeff(d,4),4*h*h*(2*g**4-4*g**3+36*g*g+2*g+5)/(45*g*g))
    eq(series.coeff(d,4).subs(g,2),S.Rational(153,5))
    shift=-series.coeff(d,4).subs(g,2)/series.coeff(d,2).diff(g).subs(g,2)
    eq(shift,S.Rational(51,40))
    z=d*d
    lower=3*z*z*(363*z**6-2310*z**5+5259*z**4-19120*z**3+
                 60608*z*z-75520*z+261120)/25600
    trunc=S.Rational(3,2)+3*z/8+33*z*z/160
    eq((W**2*(B-1)).subs({g:2,A:d*trunc}),lower)
    eq(S.diff(J1,g)-S.diff(J1,A)*d/W,
       2*d*d*(2*g*(h*h-s2)-h*W-2*m*W)/W**3)
    return True


def criterion(d,g):
    W=g*g-d*d
    m=(1-d*d)*((atanh(d)+atanh(d/g))/d-g/W)
    return m*m+4*d*d*(1+g)*(g+d*d)/(W*W)-1


def critical(d):
    left,right=2.,1+sqrt(1+3*d*d)
    for _ in range(60):
        z=.5*(left+right)
        if criterion(d,z)>0:
            left=z
        else:
            right=z
    return .5*(left+right)


def plot():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':8,
                         'axes.spines.top':False,'axes.spines.right':False,'axes.linewidth':.7})
    x=[i/800 for i in range(801)]
    t=[2]+[critical(z) for z in x[1:-1]]+[3]
    fig,ax=plt.subplots(figsize=(3.44,2.62),layout='constrained')
    ax.fill_between(x,x,t,color='#d7ede8')
    ax.fill_between(x,0,x,color='#ecedf1')
    ax.plot(x,x,lw=1.25,color='#687786')
    ax.axhline(2,color='#687786',lw=.9,ls=(0,(4,3)))
    ax.plot(x,t,color='#006b60',lw=1.8)
    ax.text(.09,1.22,'Six states save',color='#005448',fontsize=9)
    ax.text(.09,.98,'dissipation',color='#005448',fontsize=9)
    ax.text(.08,2.62,r'$V_6=V_7=U$',color='#172b48',fontsize=9)
    ax.text(.27,2.25,r'$g_{\mathrm{s}}(d)$',color='#005448')
    ax.text(.78,.18,r'$g\leq d$',color='#495865',ha='center')
    for p,q,s,tx,ty in [(.6,.66,'Park',.27,.67),(.6,2.2,'Poisson',.77,1.61)]:
        ax.scatter([p],[q],color='#a74125',s=17,edgecolors='white',linewidth=.5,zorder=6)
        ax.annotate(s,(p,q),(tx,ty),arrowprops=dict(arrowstyle='-',color='#a74125',lw=.75),
                    ha='center',va='center',color='#8a371e',fontsize=7.5)
    ax.set(xlim=(0,1),ylim=(0,3.1),xlabel=r'Return deficit amplitude $d$',ylabel=r'Hidden rate parameter $g$',
           yticks=[0,.5,1,1.5,2,2.5,3])
    for ext in ('pdf','png'):
        fig.savefig(ROOT/('phase.'+ext),dpi=260)
    plt.close(fig)
    # Net stationary currents in conditional units. Every depicted edge is reciprocal.
    fig,ax=plt.subplots(figsize=(3.4,1.68),layout='constrained')
    ax.set(xlim=(-.68,3.63),ylim=(-.52,1.47))
    ax.axis('off')
    teal,navy,red='#006b60','#172b48','#9e371b'
    def arrow(start,end,color,label,offset):
        ax.annotate('',xy=end,xytext=start,arrowprops=dict(
            arrowstyle='-|>',lw=1.45,color=color,shrinkA=8,shrinkB=8,mutation_scale=9))
        xx,yy=[.5*(u+v)+k for (u,v,k) in zip(start,end,offset)]
        ax.text(xx,yy,label,ha='center',va='center',color=color,fontsize=7.3)
    witness=exact_noisy()
    rates,pi=witness['generator'],witness['stationary']
    def net(i,j):
        cur=2*(pi[i]*rates[i][j]-pi[j]*rates[j][i])
        assert cur>0
        return f'{float(cur):.3f}'
    for i,l in enumerate((net(0,1),net(1,2))):
        assert net(i+4,i+3)==l
        p0,p1=i*1.56,(i+1)*1.56
        arrow((p0,1),(p1,1),teal,l,(0,.15))
        arrow((p1,0),(p0,0),teal,l,(0,-.15))
    for k,l in enumerate((net(3,0),net(1,4),net(2,5))):
        p=1.56*k
        arrow((p,int(k!=0)),(p,int(k==0)),red,l,(.26 if k!=2 else -.27,0))
    for r,group in enumerate((range(3,6),range(3))):
        values=[f'{float(rates[i][(i+3)%6]):.3f}' for i in group]
        ax.text(-.54,r,'+' if r else '−',ha='center',va='center',color=navy,
                fontsize=11,fontweight='bold')
        for k,num in enumerate(values):
            p=1.56*k
            ax.scatter([p],[r],s=108,facecolor=navy,edgecolor='white',lw=.5,zorder=5)
            ax.text(p,r+.29*(1 if r else -1),num,ha='center',va='center',
                    color=navy,fontsize=7.4,fontweight='bold')
    for ext in ('pdf','png'):
        fig.savefig(ROOT/('network.'+ext),dpi=260)
    plt.close(fig)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--plot',action='store_true')
    args=parser.parse_args()
    out=dict(noisy=exact_noisy(),collision=collision_cases(),checksums=polynomial_certificate(),
             algebra=algebra(),g_s_at_d_3_5=critical(.6))
    assert isclose(out['g_s_at_d_3_5'],2.38498791785254,abs_tol=1e-11)
    (ROOT/'checks.json').write_text(json.dumps(out,indent=2,default=str)+'\n',encoding='utf8')
    if args.plot:
        plot()
    print('Exact six-state saving interval',out['noisy']['saving_bounds'])
    print('Algebra and signs passed. Collision examples')
    for row in out['collision']:
        print(row)
