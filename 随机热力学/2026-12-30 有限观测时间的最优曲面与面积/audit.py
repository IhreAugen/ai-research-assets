"""Audit the exported evidence, including the failed spectral comparisons."""
from pathlib import Path
import csv
import json
import math
from flint import arb as B, ctx
from witness import witness
from branch import bracket
from contours import network,asymptotic
from hashlib import sha256

BASE=Path(__file__).resolve().parent
ctx.prec=160
NAMES=["ansatz","interpolation","branch","models","response","contours","modes",
       "heat","profiles","log_integral"]
META=["coefficients","comparison_checks","symbolic"]
def load():
    out={}
    for key in NAMES:
        with (BASE/(key+".csv")).open(encoding="utf8") as f:
            out[key]=list(csv.DictReader(f))
    for key in META:
        out[key]=json.loads((BASE/(key+".json")).read_text(encoding="utf8"))
    return out

def near(x,y,tol=1.e-12):assert abs(float(x)-float(y))<tol,(x,y)
def between(x,a,b):
    assert x>B(str(a)) and x<B(str(b)),(x,a,b)
def check(d):
    assert [tuple(map(int,r.values())) for r in d["ansatz"]]==witness()
    raw=d["coefficients"]
    assert (raw["bits"],raw["NC"],raw["NG"])==(140,116,116)
    assert raw["poly_nonzero"]==290 and raw["operator_nonzero"]==521
    q={k:B(v) for k,v in raw["bounds"].items()}
    for key,a,b in [
       ("eps","7.92e-11","7.94e-11"),("amp",1.830,1.831),
       ("Z","35.89270325764","35.89270325765"),
       ("edge",".01653156293799",".016531562938"),
       ("twice_W","6.96621218e-7","6.96621223e-7"),
       ("twice_V",".0011498465986",".0011498465991"),
       ("short_gain","1.19780181228","1.19780181229")]:
        between(q[key],a,b)
    def overlaps(x,y):assert (x-y).contains(0),(x,y)
    overlaps(q["E"],B(2).log()/(16*B.pi()))
    overlaps(q["K2"],q["second"]*q["Z"])
    overlaps(q["short_gain"],(q["K2"]-16*B.pi()**2)/27)
    overlaps(q["edge"],(1+B(2).sqrt()).log()/(12*B(2).sqrt()*B.pi()))
    assert abs(q["edge"]-q["edge_by_trial"]) < B("1e-13")
    overlaps(q["V_trial"],q["raw"]/q["Z"]**3)
    overlaps(q["W_trial"],q["energy"]/q["Z"]**4)
    overlaps(q["W"]*2,q["twice_W"])
    overlaps(q["V"]*2,q["twice_V"])
    eps=q["eps"]
    for sign in (-1,1):
        overlaps(q["V"],q["V_trial"]/(1+sign*eps)**2)
        overlaps(q["W"],(q["W_trial"].sqrt()+sign*q["sqrt_W_error"])**2)
    for i,row in enumerate(d["interpolation"]):
        assert int(row["axis"])==i%3 and row["field"]==("residual" if i<3 else "potential")
        between(B(row["tail"]),0,"1e-19")
        overlaps(B(row["bound"]),B(row["tail"])+B(row["l1"]))
        assert B(row["max_node_abs"])<B(row["bound"])
        assert B(row["bound"])<(B("8e-11") if i<3 else B(2))
    for key,limit in [("symbolic",40),("comparison_checks",13)]:
        assert len(set(d[key]["labels"]))==limit
    assert d["symbolic"]["count"]==40
    assert d["comparison_checks"]["rows"]==181
    for j,r in enumerate(d["branch"],-120):
        assert int(r["j"])==j
        t=(B(j)/30*B(10).log()).exp()
        overlaps(B(r["time"]),t)
        a=bracket(t,q["Z"],q["edge"])
        for val,field in zip((*a,a[0]/q["edge"],a[1]/q["edge"]),list(r)[2:]):
            overlaps(val,B(r[field]))
    for t,a in d["comparison_checks"]["fraction"].items():
        lo,hi=bracket(B(t),q["Z"],q["edge"])[:2]
        overlaps(B(a[0]),lo/q["edge"])
        overlaps(B(a[1]),hi/q["edge"])
    for j,r in enumerate(d["models"]):
        n,i=int(r["n"]),int(r["site"])
        A,W=network(n)
        near(r["edge_to_prev"],-A[i,i-1])
        near(r["gx"],W[i,1])
        near(r["gy"],W[i,2])
        s,l,*_=asymptotic(A,W)
        near(r["short"],s[i])
        near(r["long"],l[i])
    for r in d["response"]:
        t=float(r["T"])
        assert float(r["min_r"])>0 and float(r["span"])<4.e-12
        assert r["side"]==("long" if t>=1 else "short")
        gain=float(r["canonical"])-float(r["candidate"])
        assert gain>0
        near(r["ratio"],gain/float(r["slope"])*(t**3 if t>=1 else t**-2))
        if t>=1024 or t<.00025:
            assert abs(float(r["ratio"])-1)<.002 and float(r["profile_error"])<.003
    for i,r in enumerate(d["contours"]):
        assert r["form"]==("centered" if i%2 else "fixed")
        assert float(r["error"])<5.e-9 and float(r["principal"])>0
        v=float(r["contour_base"])
        dr=float(r["contour_derivative"])
        near(v,r["base"],5.e-9)
        near(dr,r["derivative"],5.e-9)
        near(v+dr+float(r["remainder"]),r["trial"],5.e-9)
        near(r["relative_correction"],float(r["remainder"])/float(r["principal"])-1)
    for r in d["modes"]:
        near(r["edge_missed"],float(q["edge"])-float(r["edge"]),1.e-15)
        near(r["E_missed"],float(q["E"])-float(r["E"]),1.e-15)
        assert float(r["gram"])<2.e-10 and float(r["cross_error"])<1.e-9
    for r in d["log_integral"]:
        near(r["error"],abs(float(q["edge"])-float(r["branch"])),1.e-15)
    assert abs(float(d["log_integral"][-1]["error"]))<2.e-14
    for r in d["profiles"]:
        near(r["short"],(float(r["curvature"])+4*math.pi)/6)
        near(r["long_normalized"],float(r["long"])/float(q["edge"]))
    assert {(int(r["j"]),int(r["L"]),int(r["extra"])) for r in d["heat"]}=={
        (j,L,k) for j in range(-90,7) for L in (7,15,23,31,47,63) for k in range(4)}
    for r in d["heat"]:
        tab=d["branch"][int(r["j"])+120]
        lo,hi=float(r["lo"]),float(r["hi"])
        near(lo,float(B(tab["low_fraction"])))
        near(hi,float(B(tab["high_fraction"])))
        for col in ("raw","adjusted"):
            x=float(r[col])
            near(r[col+"_miss"],max(0,lo-x,x-hi))
    rows={name:len(d[name]) for name in NAMES}
    assert list(rows.values())==[157,6,181,21,75,150,24,2328,322,6]
    return rows

def mutations(raw):
    tests={"ansatz":["numerator","denominator"],"interpolation":["bound","l1","tail","axis"],
           "branch":["lower","upper","time","j"],"models":["gx","long","edge_to_prev"],
           "response":["ratio","span","candidate"],"contours":["trial","relative_correction","derivative"],
           "modes":["E_missed","edge_missed"],"profiles":["curvature","long"],"heat":["raw_miss","lo"],
           "log_integral":["branch"]}
    def reject(target,field):
        group=raw[target]
        part=group[0] if target in NAMES else group["bounds"]
        old=part[field]
        part[field]="5"
        try:check(raw)
        except AssertionError:return target+"."+field
        finally:part[field]=old
        raise RuntimeError("undetected mutation "+field)
    return ([reject(k,col) for k,cols in tests.items() for col in cols]+
            [reject("coefficients",k) for k in ["short_gain","E","W_trial","twice_W","V","eps","K2","edge","Z"]])

if __name__=="__main__":
    data=load()
    rows=check(data)
    changes=mutations(data)
    check(data)
    summary={a:max(float(x[a]) for x in data["contours" if a=="error" else "response"])
             for a in ["span","error"]}
    for e in (0,1,2,3):
        seq=[r for r in data["heat"] if int(r["L"])==63 and int(r["extra"])==e]
        for k in ("raw_miss","adjusted_miss"):
            summary[k+"_"+str(e)]=max(float(x[k]) for x in seq)
    out=dict(rows=rows,total=sum(rows.values()),mutations_rejected=len(changes),
        fields=changes,maxima=summary,sha256={p.name:sha256(p.read_bytes()).hexdigest()
        for p in [BASE/(k+".csv") for k in NAMES]+[BASE/(k+".json") for k in META]})
    (BASE/"audit.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
    print(out["total"],"rows,",len(changes),"mutations rejected")
