"""Certified supremum over every record-dependent single interior reset time.

Scale points to integer coordinates. Use exact hull tests, a dyadic enclosure
of each exterior angle, and a second derivative bound between adjacent times.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
import json
from timing_bounds import Q, I, BITS, endpoint, BASE, box, machin, ceildiv
from certify import HERE, csvwrite

PI = machin()
TOL = Q >> 24
EDGE = Q >> 17


def cross(p, q):
    return p[0]*q[1]-p[1]*q[0]


def dot(p, q):
    return p[0]*q[0]+p[1]*q[1]


def sub(p, q):
    return (p[0]-q[0], p[1]-q[1])


def neg(p):
    return (-p[0], -p[1])


def hull(points):
    def chain(points):
        out = []
        for p in points:
            while len(out) >= 2 and cross(sub(out[-1], out[-2]), sub(p,out[-1])) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    p = sorted(set(points))
    return chain(p)+chain(p[::-1])


def inside(shape, p):
    return all(cross(sub(q,r),sub(p,r))>=0 for q,r in zip(shape[1:]+shape[:1],shape))


def inradius_sq(shape):
    return min(F(cross(p,q)**2,dot(sub(q,p),sub(q,p))*Q**2)
               for p,q in zip(shape,shape[1:]+shape[:1]))


def atan_pos(x, y):
    """atan(x/y) with x,y positive integers."""
    assert min(x, y)>0
    if x>y:
        return PI/2-atan_pos(y,x)
    shift=I(0)
    if 2*x>y:
        shift, x, y = PI/4, x-y, x+y
    assert abs(2*x)<=y
    v = I(F(x,y))
    sq = v.sq()
    z = I(0)
    # Alternating series for |x/y|<=1/2. Symmetric remainder 2^-91.
    for i in reversed(range(45)):
        z = I(F(1,2*i+1))-z*sq
    return shift+v*z+I(-(Q>>91), Q>>91)


def polygon(shape):
    """Mean of the squared support function at a standard normal vector."""
    result = I(0)
    angles = I(0)
    for j,p in enumerate(shape):
        r,q=shape[j-1],shape[(j+1)%len(shape)]
        u,v=sub(p,r),sub(q,p)
        x,y=cross(u,v),dot(u,v)
        assert x>0 and cross(p,q)>0
        angle = PI/2 if y==0 else atan_pos(x,abs(y))
        if y<0:
            angle=PI-angle
        angles=angles+angle
        result=result+I(F(dot(p,p),Q**2))*angle+I(F(cross(p,q),Q**2))
    assert (angles-2*PI).lo<=0<=(angles-2*PI).hi
    return result/(2*PI)


def enclose():
    points={}
    max_error=0
    @lru_cache(None)
    def vertex(t):
        nonlocal max_error
        coords = box(t,t,True,vectors=True)
        v = tuple((x.lo+x.hi)//2 for x,_ in coords)
        err = sum((x.hi-x.lo+1)//2 for x,_ in coords)
        max_error=max(max_error,err)
        points[v]=t
        points[neg(v)]=t
        return v

    # The exact polygon of rounded coordinates provides an interior test.
    coarse=[245,300,350,400,537,6333,8000,10000,13000,14050]
    for t in coarse:
        vertex(t*Q//10000)
    core=hull(points)
    rho2=inradius_sq(core)
    edge_upper=endpoint(EDGE)-BASE
    assert edge_upper.hi*1 < (I(rho2)).lo
    queue=[(EDGE,2*Q-EDGE,0)]
    visited,skipped,maxdepth=0,0,0
    certified=[]
    while queue:
        l,r,dep=queue.pop()
        visited+=1
        maxdepth=max(dep,maxdepth)
        assert dep<64
        val=box(l,r,True,vectors=True)
        if val is not None:
            (x,xx),(y,yy)=val
            if all(inside(core,(a,b)) for a in (x.lo,x.hi) for b in (y.lo,y.hi)):
                skipped+=1
                continue
            # Vector interpolation error in the Euclidean norm, via l1.
            budget=ceildiv((xx.absm()+yy.absm())*(r-l)**2,8*Q*Q)
            if budget<=TOL:
                vertex(l)
                vertex(r)
                certified.append((l,r,budget))
                continue
        m=(l+r)//2
        queue.extend([(l,m,dep+1),(m,r,dep+1)])
    shape=hull(points)
    assert max_error < Q>>95
    radius=isqrt(max(dot(p,p) for p in points))+1
    exact=polygon(shape)
    # E ||Z||^2 = 2. All true vertices within e of a rounded point,
    # all possible directions within TOL+e of the completed polygon.
    def correction(e):
        return ceildiv(2*(2*radius+e)*e,Q)
    fixed=BASE+exact
    lower=fixed.lo-correction(max_error)
    upper=fixed.hi+correction(max_error+TOL)
    assert upper-lower<Q//5000000
    samples=[dict(time_scaled=points[p],x_scaled=p[0],y_scaled=p[1]) for p in shape]
    csvwrite("menu_hull",samples)
    bounds=dict(bits=BITS,coordinate_scale=str(Q),tolerance="2^-24",edge="2^-17",
                visited=visited, core_boxes=skipped, curvature_boxes=len(certified),
                depth=maxdepth, points=len(points)//2, hull_times=len(shape)//2,
                max_coordinate_l1_scaled=max_error, max_radius=I(radius,radius).enclose(),
                core_inradius_sq=I(rho2).enclose(), edge_radius_sq=edge_upper.enclose(),
                rounded_value=fixed.enclose(), global_value=I(lower,upper).enclose(),
                decimal_scale=10**12)
    (HERE/"menu.json").write_text(json.dumps(bounds,indent=2)+"\n", encoding="utf8",newline="\n")
    print(bounds,flush=True)
    return bounds


if __name__=="__main__":
    enclose()
