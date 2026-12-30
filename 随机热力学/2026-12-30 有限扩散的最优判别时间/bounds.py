"""Eliminate lambda by exterior extrapolation of secants, exactly."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import csv
from grid import table

def get(name):
    with Path(name).open("r",encoding="utf8",newline="") as f:
        return list(csv.DictReader(f))

def pairs(rows,col):
    return [(Q(int(a["L"]),1000),Q(int(a[col]),10**9)) for a in rows]

def edges(lo,up):
    low=max(t for _,t in lo)
    z=next(q for q,r in lo if r==low)
    left=max(q for q,r in up if q<z and r<low)
    right=min(q for q,r in up if q>z and r<low)
    assert all(l<=h for x,l in lo for y,h in up if x==y)
    points=sorted({q for q,r in up if left<=q<=right})
    panels=[]
    for a,b in zip(points,points[1:]):
        # f(t) is dominated on [a,b] by a family of affine functions.
        lines=[]
        for x,u in up:
            for y,l in lo:
                if y<x<=a or b<=x<y:
                    m=(u-l)/(x-y)
                    lines.append((m,u-x*m))
        assert lines
        cand=[a,b]+[(d-c)/(m-n) for (m,c),(n,d) in combinations(lines,2)
                    if m!=n and a<=(d-c)/(m-n)<=b]
        def h(t):
            return min(m*t+c for m,c in lines)
        vmax,p=max((h(t),t) for t in cand)
        good=[a,b]
        possible=True
        for m,c in lines:
            if m>0: good[0]=max(good[0],(low-c)/m)
            elif m<0: good[1]=min(good[1],(low-c)/m)
            elif c<low: possible=False
        possible=possible and good[0]<=good[1]
        assert possible==(vmax>=low)
        panels.append(dict(left=a,right=b,lines=len(lines),peak=p,upper=vmax,
                           allowed_lo=good[0] if possible else "",
                           allowed_hi=good[1] if possible else ""))
    mx=max(d["upper"] for d in panels)
    l=min(d["allowed_lo"] for d in panels if d["allowed_lo"]!="")
    r=max(d["allowed_hi"] for d in panels if d["allowed_hi"]!="")
    return panels,(low,mx,l,r)
def main():
    allrows=[];overview=[]
    for k,f,g in [("full","continuous.csv","continuous.csv"),
                  ("stripped","lower.csv","upper.csv")]:
        panels,z=edges(pairs(get(f),"lb_nano"),pairs(get(g),"ub_nano"))
        allrows.extend([dict(view=k,**d) for d in panels])
        overview.append(dict(view=k,low=z[0],high=z[1],lam_lo=z[2],lam_hi=z[3]))
        print(k,[float(t) for t in z])
    table("panels.csv",allrows)
    table("envelopes.csv",overview)
if __name__=="__main__":
    main()
