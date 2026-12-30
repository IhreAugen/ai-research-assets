"""Finite-duration bounds via scalar comparison on the north hemisphere."""
from pathlib import Path
from flint import arb as B, ctx
import sympy as s
import json
import csv
BASE=Path(__file__).resolve().parent
ctx.prec=160

def algebra():
    v,w,x=s.symbols("v w x", real=True)
    arr=[]
    def check(p,label):
        assert s.simplify(p)==0,label
        arr.append(label)
    # v=x_1^2+x_2^2, w=x_1^2*x_2^2
    a=1-v+w
    q=11*v-13*v*v+(20*v-5)*w
    check(20*v*a-7*v*(2-v)-5*a+4+1-q,"expanded degree three image")
    for i,j in enumerate((0,v**2/4)):
        h=q.subs(w,j)
        assert s.Poly(s.cancel((h+2*v)/(v*(1-v))) if not i else s.cancel((h+2*v)/v),v).count_roots(0,1)==0
        assert (h+2*v).subs(v,s.Rational(1,2))>0
        # Q>=-2v by checking both affine endpoints. The other side follows by squaring
        # only when h >= 0. Sturm handles rational endpoints exactly.
        end=1 if i else s.Rational(11,13)
        p=s.Poly(s.cancel((25*v*a.subs(w,j)-h**2)/v),v)
        assert p.eval(0)>0 and p.count_roots(0,end)==0
        arr.extend([f"upper endpoint {i}",f"lower endpoint {i}"])
    check(s.diff(25*v*a-q**2,w,2)+2*(20*v-5)**2,"concavity in w")
    check(q.subs(w,0)-v*(11-13*v),"sign after 11/13")
    A=(5-s.sqrt(17))/2
    B1=(5+s.sqrt(17))/2
    check(A+B1-5,"sum of rates")
    check(A*B1-2,"product of rates")
    b=(B1*s.exp(-A*x)-A*s.exp(-B1*x))/(B1-A)
    check(b.subs(x,0)-1,"unit initial data")
    check(s.diff(b,x).subs(x,0),"zero initial slope")
    check(s.diff(b,x,2)+5*s.diff(b,x)+2*b,"homogeneous majorant")
    check(s.diff(b,x,2).subs(x,0)+2,"small-time matching")
    return arr

def load():
    d=json.loads((BASE/"coefficients.json").read_text(encoding="utf8"))["bounds"]
    return B(d["Z"]),B(d["edge"])

def bracket(T,Z,H):
    # u=Z*T. Endpoints in this function are real balls.
    u=Z*T
    a=(5-B(17).sqrt())/2
    b=5-a
    k=2*(B(2)/3)**(B(3)/2)
    coeff=((a,b/(b-a)),(b,-a/(b-a)))
    def E(r):return (-r*u).exp()
    def mass(r):return (1-E(r))/r
    def prod(r,s,same=False):
        return u*E(r) if same else (E(r)-E(s))/(s-r)
    lo1=(mass(k)-sum(d*prod(k,r) for r,d in coeff))/(3*Z)
    tail=sum(d*E(r)/r for r,d in coeff)
    conv=sum(d*f*prod(r,s,i==j) for i,(r,d) in enumerate(coeff)
             for j,(s,f) in enumerate(coeff))
    lo2=H-(tail+conv)/(3*Z)
    hi1=((B(6).sqrt()*u).sinh()/B(6).sqrt()-u)/(9*Z)
    hi2=sum(d*(mass(r)-prod(r,k)) for r,d in coeff)/(3*Z)
    # Close to the limit its positive gap may be below the ball width.
    low=max(lo1.lower(),lo2.lower())
    high=min(hi1.upper(),hi2.upper(),H.upper())
    assert low>0 and high>0 and not (low>high)
    return low,high,lo1,lo2,hi1,hi2

def main():
    tests=algebra()
    Z,H=load()
    rows=[]
    for j in range(-120,61):
        t=(B(j)/30*B(10).log()).exp()
        lo,hi,*parts=bracket(t,Z,H)
        rows.append([j,*[v.str(21,radius=True,more=True) for v in
                    [t,lo,hi,*parts,lo/H,hi/H]]])
    with (BASE/"branch.csv").open("w",encoding="utf8",newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow(["j","time","lower","upper","early_lower","late_lower",
                      "cosh_upper","integral_upper","low_fraction","high_fraction"])
        out.writerows(rows)
    cases={}
    for s in ["0.001","0.01","0.05","0.1","0.3","0.5","1"]:
        cases[s]=[v.str(25,radius=True,more=True) for v in
                  [u/H for u in bracket(B(s),Z,H)[:2]]]
    (BASE/"comparison_checks.json").write_text(json.dumps(
        dict(bits=ctx.prec,labels=tests,rows=len(rows),fraction=cases),indent=2)+"\n",encoding="utf8",newline="\n")
    print(len(tests),"exact checks,",len(rows),"durations")
    for j in [.01,.05,.1,.3,.5,1]:
        lo,hi=bracket(B(str(j)),Z,H)[:2]
        print(j,float(lo/H),float(hi/H))

if __name__=="__main__":main()
