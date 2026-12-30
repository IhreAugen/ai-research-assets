"""Global support line for all preselected symmetric thresholds. Arb, 192 bits."""
from flint import arb,ctx
from modes import modes
from grid import table
ctx.prec=192
spec=[(w/b,(1+b/8).sqrt()/2) for b,w in modes(ctx.prec)]
one=arb(1)
def eps(a):return one/(1+a.exp())

def jet(a,lam):
    # Return function, slope and second derivative of M+lambda*(error-.2).
    h=a/2
    t=h.tanh()
    q=(1-t*t)/2
    u=t/2
    m=h.cosh()
    f=a*t/32+lam*((1-t)/2-one/5)
    d=(t+a*q)/32-lam*q/2
    dd=(2*q-a*t*q)/32+lam*t*q/2
    for b,k in spec:
        x=k*a
        r=m/x.cosh()
        z=x.tanh()
        y=u-k*z
        f+=b*(1-r)
        d-=b*r*y
        dd-=b*r*(y*y+q/2-k*k*(1-z*z))
    return f,d,dd

def isolate(a,l,r):
    for _ in range(92):
        m=(l+r)/2
        _,d,_=jet(m,a)
        if d>0:r=m
        else:
            assert d<0
            l=m
    assert jet(l,a)[1]<0<jet(r,a)[1]
    return l.union(r)
def root_guess():
    a=arb(".0333");b=arb("2.795");z=arb("1.3068")
    for _ in range(5):
        f,x,p=jet(a,z);g,y,q=jet(b,z)
        h=(g-f)/(eps(a)-eps(b))
        a=a-(x-h*eps(a)*(1-eps(a)))/p
        b=b-(y-h*eps(b)*(1-eps(b)))/q
        z=z+h
        a=a.mid();b=b.mid();z=z.mid()
    return a,b,z

def excludes():
    a,b,z=root_guess()
    # Uniform exclusions outside two convex neighborhoods. All endpoints exact.
    lo=z-arb(2)**-78;hi=z+arb(2)**-78
    lam=lo.union(hi)
    L=arb(1)/64;R=arb(3)/64
    B=arb(21)/8;C=arb(3)
    val=max(float(jet(y,lam)[0]) for y in [a,b])
    bound=arb(".386883")
    assert val<.386883 and jet(a,lam)[0]<bound and jet(b,lam)[0]<bound
    cover=[]
    def prove(l,r,kind,k=0):
        assert k<30
        t=l.union(r)
        if kind=="convex":
            v=jet(t,lam)[2]
        else:
            # Signed slope interval applied to the midpoint witness.
            m=(l+r)/2
            v=jet(m,lam)[0]+(t-m)*jet(t,lam)[1]-bound
        if v>0:
            cover.append(dict(what=kind,lo=str(float(l)),hi=str(float(r)),
                              slack_lower=f"{float(v.lower())*.999:.12e}"))
            return
        m=(l+r)/2
        prove(l,m,kind,k+1);prove(m,r,kind,k+1)
    for l,r,kind in [(arb(0),L,"value"),(L,R,"convex"),(R,B,"value"),
                     (B,C,"convex"),(C,arb(24),"value")]:
        prove(l,r,kind)
    assert arb(24)*(arb(12).tanh())/32-hi/5>bound
    for l,r in [(L,R),(B,C)]:
        assert jet(l,lam)[1]<0<jet(r,lam)[1]
    roots=[]
    for x,sign in [(lo,-1),(hi,1)]:
        p=isolate(x,L,R);q=isolate(x,B,C)
        f=jet(p,x)[0];g=jet(q,x)[0]
        assert (f-g)*sign>0
        roots.append((p,q))
    p=roots[0][0].union(roots[1][0])
    q=roots[0][1].union(roots[1][1])
    assert eps(p)>one/5>eps(q)
    w=(one/5-eps(q))/(eps(p)-eps(q))
    t=jet(p,lam)[0]
    j=jet((one*4).log(),0)[0]
    k=(3*jet((one*11/9).log(),0)[0]+5*jet((one*19).log(),0)[0])/8
    table("threshold_cover.csv",cover)
    rows=[]
    for key,e in [("left",p),("right",q),("lambda",lam),("probability_left",w),
                  ("error_left",eps(p)),("error_right",eps(q)),("best_mixture",t),
                  ("log4",j),("old_mixture",k)]:
        r=10**15
        m=int((e*r).floor().unique_fmpz())
        assert arb(m)/r<e<arb(m+1)/r
        rows.append(dict(quantity=key,lower_1e15=m,upper_1e15=m+1))
        print(key,e.str(18))
    table("thresholds.csv",rows)
    print("support cover",len(cover))
if __name__=="__main__":
    excludes()
