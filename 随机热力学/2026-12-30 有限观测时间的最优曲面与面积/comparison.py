"""Verified continuum bounds on the double cover. See window_proofs, Sec. IX.
The search code and any floating-point spectral data are excluded here.
"""
from collections import defaultdict
import csv
import json
from pathlib import Path
from flint import arb as B, arb_mat, ctx

BASE=Path(__file__).resolve().parent
SCALE=10**18
BITS=140
NC=116
NG=116

def read_poly(path):
    coeff={}
    with path.open(encoding="utf8") as f:
        for row in list(csv.reader(f))[1:]:
            i,j,k,p,q=map(int,row)
            assert q==SCALE and min(i,j,k)>=0 and i>=j and i+j+k<=12
            assert (i,j,k) not in coeff
            coeff[i,j,k]=coeff[j,i,k]=p
    assert sum(map(abs,coeff.values()))<256*SCALE
    # Product rule on the sphere. We use the functions
    # sqrt(1-x_i^2). This applies to the third vector component.
    image=defaultdict(int)
    for ijk,a in coeff.items():
        shift=tuple(v+1 for v in ijk)
        image[shift]+=2*a
        for h,v in enumerate(ijk):
            if not v:continue
            # -Delta r^v = v(v+1)r^v - v^2 r^(v-2)
            dec=tuple(d-2*(h==k) for k,d in enumerate(shift))
            image[shift]+=a*v*(v+1)
            image[dec]-=a*v*v
            # Cross term with x_3
            image[shift]+=2*a*v
            if h!=2:image[dec]-=2*a*v
            for g in range(h):
                if not ijk[g]:continue
                # <dr_h,dr_g> = -(1-r_h^2)(1-r_g^2)/(r_h r_g)
                for m in (0,1):
                    for n in (0,1):
                        addr=tuple(d-2*m*(k==h)-2*n*(k==g) for k,d in enumerate(shift))
                        image[addr]+=a*2*v*ijk[g]*(-1)**(m+n)
    assert all(min(k)>=0 and sum(k)<=15 for k in image)
    assert sum(map(abs,image.values())) < 2**16*SCALE
    return coeff,dict(image)

def terms(poly):
    # Freeze the order for evaluation on real Arb nodes.
    return [(i,j,k,B(v)/SCALE) for (i,j,k),v in sorted(poly.items()) if v]

def powers(x):
    a=[B(1),x]
    for _ in range(2,14):a.append(a[-1]*x)
    return a

def at(P,p):
    x,y,z=p
    return sum(c*x[i]*y[j]*z[k] for i,j,k,c in P)

def coords(s,t,gradient=False):
    a=(1+t*t).sqrt()
    b=(1+s*s*t*t).sqrt()
    c=(1+s*s).sqrt()
    u=(1+s*s*(1+t*t)).sqrt()
    r=[s*a/u,b/u,c/u]
    p=[powers(x) for x in r]
    if not gradient:return p
    ds=[y/u-x*s*(1+t*t)/(u*u) for x,y in zip(r,[a,s*t*t/b,s/c])]
    dt=[y/u-x*s*t/(u*u) for x,y in zip(r,[t/a,s*t/b,B(0)])]
    return p,r,ds,dt,1/(a*b*c),u

def rotate(p,i):
    return p[(i+1)%3],p[(i+2)%3],p[i]

def chebyshev(P,L,n):
    # Interpolate on n Gauss-Chebyshev nodes per axis, then use |T_k|<=1.
    # The ellipse error is bounded one variable at a time (R=2).
    tab=[(B(j)/(2*n)).cos_pi() for j in range(4*n)]
    x=[(1+tab[2*i+1])/2 for i in range(n)]
    d=arb_mat(n,n,[tab[(k*(2*i+1))%(4*n)]*(2 if k else 1)/n
                   for k in range(n) for i in range(n)])
    error=B(1+2*n)**2 * 4 * (B(2)**35)/(B(2)**n)
    assert error < B("1e-19")
    tables=[[] for _ in range(6)]
    for s in x:
        for t in x:
            p=coords(s,t)
            for i in range(3):
                q=rotate(p,i)
                tables[i].append(at(L,q)-1)
                tables[i+3].append(at(P,q))
    rows=[]
    for k,vals in enumerate(tables):
        m=d*arb_mat(n,n,vals)*d.transpose()
        size=sum(abs(c).upper() for c in m.entries())
        if k<3:assert size+error < B("8e-11")
        else:assert size+error < 2
        rows.append([k%3,"residual" if k<3 else "potential",max(abs(x).upper() for x in vals),
                     size,error,(size+error).upper()])
    return rows

def field(P,der,p,r):
    # H0 = sum_i n_i^2 f_i^2 / 3. Return also its r derivatives.
    value=0
    grad=[0,0,0]
    for i in range(3):
        q=rotate(p,i)
        f=at(P,q)
        v=1-r[i]*r[i]
        value+=v*f*f
        grad[i]-=2*r[i]*f*f
        for j in range(3):
            grad[(i+1+j)%3]+=2*v*f*at(der[j],q)
    return value/3,[a/3 for a in grad]

def cubature(P,n):
    # Tensor Gauss. Nodes and positive weights are enclosed in Arb.
    D=[[(i-(h==0),j-(h==1),k-(h==2),c*(i,j,k)[h])
        for i,j,k,c in P if (i,j,k)[h]>0] for h in range(3)]
    grid=[tuple(z/2 for z in B.legendre_p_root(n,j,True)) for j in range(n)]
    grid=[(x+B(1)/2,w) for x,w in grid]
    assert (sum(w for x,w in grid)-1).contains(0)
    def dot(g,h):return sum(a*b for a,b in zip(g,h))
    z=raw=energy=second=0
    for s,ws in grid:
        for t,wt in grid:
            p,r,ds,dt,b,u=coords(s,t,True)
            value,grad=field(P,D,p,r)
            sv=dot(grad,ds)
            tv=dot(grad,dt)
            w=ws*wt
            z+=48*w*b
            raw+=48*w*value*b
            energy+=12*w*s/u*((1+s*s)*sv**2-2*t*sv*tv+(1+t*t)*tv**2)
            second+=48*w*(s/u**3)**2/b
    # Positive weights exact on degrees 0,...,2n-1 in either variable.
    tail=16*B(2)**(140-2*n)
    assert tail<B("1e-25")
    return [v+B(0,tail) for v in (z,raw,energy,second)],tail

def show(x):
    return x.str(27,radius=True,more=True)

def record(path,data):
    path.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf8",newline="\n")

def main():
    ctx.prec=BITS
    P,L=map(terms,read_poly(BASE/"ansatz.csv"))
    table=chebyshev(P,L,NC)
    with (BASE/"interpolation.csv").open("w",encoding="utf8",newline="") as f:
        cw=csv.writer(f,lineterminator="\n")
        cw.writerow(["axis","field","max_node_abs","l1","tail","bound"])
        for i,key,*xs in table:cw.writerow([i,key,*map(show,xs)])
    eps=max(x[-1] for x in table[:3]).upper()
    amp=max(x[-1] for x in table[3:]).upper()
    print("residual, amplitude",show(eps),show(amp),flush=True)
    (z,raw,eg,second),tail=cubature(P,NG)
    assert z>35 and z<37
    # Vector scaling is n/sqrt(3).
    pi=B.pi()
    edge=(1+B(2).sqrt()).log()/(12*B(2).sqrt()*pi)
    check=at(P,[powers(B(k)) for k in (1,1,0)])/(3*z)
    assert abs(check/edge-1)<eps
    e=B(2).log()/(16*pi)
    vv=raw/z**3
    ww=eg/z**4
    vk=second*z
    gain=(vk-16*pi*pi)/27
    eta=B(0,eps)
    V=vv/(1+eta)**2
    # Energy of the vector Poisson error <= eps^2 E by comparison.
    m=amp/(z*B(3).sqrt())
    err=(eps/(1-eps)+eps)*m*e.sqrt()
    W=(ww.sqrt()+B(0,err))**2
    assert V>3*e*e and W>0 and gain>0
    out={"bits":BITS,"NC":NC,"NG":NG,"poly_nonzero":len(P),"operator_nonzero":len(L),
         "bounds":{k:show(x) for k,x in dict(
             eps=eps,amp=amp,cubature_tail=tail,Z=z,raw=raw,energy=eg,second=second,
             K2=vk,short_gain=gain,edge=edge,edge_by_trial=check,E=e,V_trial=vv,
             W_trial=ww,sqrt_W_error=err,V=V,W=W,twice_V=2*V,twice_W=2*W).items()}}
    record(BASE/"coefficients.json",out)
    print("V, W, gain",V,W,gain)

if __name__=="__main__":main()
