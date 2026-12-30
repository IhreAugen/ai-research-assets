"""Construct trial functions. Only the recalculated residual bounds are used."""
import os, math, csv
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
from mesh import data, change, pieces
from enclosures import profile, longitudinal, occupation, modal_weights, functional
from build import load

# L = 1000*lambda. U is the list of margins in millionths of a time unit.
CASES=[(128,1425),(160,1305),(192,1365),(224,1395),
       (256,1425),(224,1455),(192,1485),(160,1545)]
def margins(n):
    return {128:[500,600,700,800,900],160:[360,420,500,560,620],
            192:[280,335,380,415,460],224:[230,260,295,325,365],
            256:[185,210,235,260,285]}[n]

def table(file,rows):
    with Path(file).open("w",encoding="utf8",newline="") as dst:
        w=csv.DictWriter(dst,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

class Multigrid:
    def __init__(self,n,lam):
        self.n=n
        self.coarse=Multigrid(n//2,lam) if n>12 else None
        self.x,self.y,self.A,self.B,self.O,r,self.g=data(n,lam)
        self.rhs=r*self.g[:,None,None]
        self.q=np.broadcast_to(self.O[:,None,None],(n+1,)*3).copy()
        self.c=np.zeros_like(self.q)
        self.m=np.zeros_like(self.q)
    def smooth(self,k,w):
        return load().smooth(self.n,self.q,self.A,self.B,self.O,self.rhs,k,w,0.,np.zeros(1))
    def residual(self):
        load().defect(self.n,self.q,self.A,self.B,self.rhs,self.O,self.c,self.m)
    def cycle(self):
        h=self.coarse
        if h is None:
            self.smooth(36,1.68);return
        self.smooth(4,1.46)
        self.residual()
        q=self.q[::2,::2,::2]
        h.q[:]=q
        h.residual()
        load().coarsen(self.n,self.m,h.rhs)
        h.rhs*=.76
        h.rhs+=h.c
        h.cycle()
        load().refine(self.n,self.q,h.q-q,self.O)
        return self.smooth(4,1.46)
    def start(self):
        if self.coarse:
            self.coarse.start()
            self.q[:-1]=0.
            load().refine(self.n,self.q,self.coarse.q,self.O)
        else:
            self.smooth(400,1.68)
        for _ in range(6):
            self.cycle()


def solve(n,L):
    assert n in [128,160,192,224,256] and 1200<=L<=1600
    z=Multigrid(n,L/1000)
    z.start()
    for j in range(86):
        d=z.cycle()
        if d<9.e-11:
            break
    assert 0<=d<9.e-11
    return z.q,j+1,d

def mesh_ok(x,y,n):
    for a,last in [(x,.875),(y,.5)]:
        assert a.shape==(n+1,) and a[0]==0. and a[-1]==last
        assert np.all(a*2**33==np.rint(a*2**33))
        assert np.min(np.diff(a))>=.00048 and np.max(np.diff(a))<.021

def trial_ok(X,n):
    assert X.shape==(n+1,n+1,n+1,8) and X.flags.c_contiguous
    # Stream maxima so the checks need only one layer of extra RAM.
    limits=np.array([1.,4.,15.,1000.,15.,1000.,1000.,300000.])
    for block in X:
        assert np.max(block)<300000 and np.min(block)>-300000
        assert np.all(np.max(np.abs(block),axis=(0,1))<limits)
    for k in range(3):
        a=np.moveaxis(X,k,0)
        for j in range(8):
            if (1<<k)&j:
                assert not np.any(a[0,:,:,j])
                if k:
                    assert not np.any(a[-1,:,:,j])
    return True

def residual(n,L,Q):
    x,y,_,_,_,_,_=data(n,L/1000)
    mesh_ok(x,y,n)
    for k,z in enumerate((x,y,y)):
        Q=change(Q,k,z,1.)
    X=pieces(Q,x,y)
    del Q
    trial_ok(X,n)
    G,O,E=longitudinal(x,L)
    F,R=profile(y)
    W=occupation(x,y)
    A=modal_weights(y)
    assert G.min()>=1 and G.max()<17 and np.all(G[:,3]>=G.max(axis=1))
    assert 0<O.min() and O.max()<=.81 and 0<E.min() and E.max()<.00001
    assert np.max(abs(F))<=33 and 0<R.min() and R.max()<.01
    assert np.max(abs(A[:,0]))<.1 and np.max(abs(A[:,1]))<.0003
    vals=functional(X,A)
    assert .2<vals<.75
    eta=np.array(margins(n))*1.e-6
    s=np.zeros((n,12))
    load().audit(n,x,y,X,G,O,F,E,R,W,s,eta)
    assert np.isfinite(s).all() and (s>=0).all() and (s[:,11]==n*n).all()
    assert s[:,10].max()<eta.min()-1.e-10 and s[:,0].max()<.001
    penalties=[math.fsum(s[:,i]) for i in range(1,4)]
    cost=vals-L/5000
    low=cost-max(s[:,0])-sum(penalties)
    margins_rows=[]
    up=100.
    for a,v in enumerate(margins(n)):
        charged=math.fsum(s[:,4+a])
        upper=cost+charged+v/1.e6
        up=min(up,upper)
        margins_rows.append(dict(n=n,L=L,margin_ppm=v,charge=f"{charged:.12f}",
                                 padded_upper=f"{math.ceil((upper+5.e-8)*1.e9)/1.e9:.9f}"))
    # An additional 5e-8 covers global accumulations.
    row=dict(n=n,L=L,cells=n**3,centre=f"{cost:.12f}",
             excess=f"{s[:,0].max():.12f}",positive=f"{penalties[0]:.12f}",
             source=f"{penalties[1]:.12f}",arithmetic=f"{penalties[2]:.12f}",
             exit_max=f"{s[:,10].max():.12f}",
             lb_nano=math.floor((low-5.e-8)*1.e9),
             ub_nano=math.ceil((up+5.e-8)*1.e9))
    slabs=[dict(n=n,L=L,i=i,x_hi=f"{x[i+1]:.12f}",excess=f"{a[0]:.12f}",
                positive=f"{a[1]:.12f}",source=f"{a[2]:.12f}",
                arithmetic=f"{a[3]:.12f}",**{f"charge{j}":f"{a[4+j]:.12f}" for j in range(5)})
           for i,a in enumerate(s)]
    return row,margins_rows,slabs

def profiles(n,L,q):
    x,y,_,_,O,r,_=data(n,L/1000)
    ygrid=np.arange(n+1)
    # Diagnostic interpolation of the boundary and its zero-mode moment.
    ix=np.argmax(q>=O[:,None,None]-1.e-13,axis=0)
    assert ix.min()>0 and ix.max()<=n
    a=8*(x[ix]+x[ix-1])/2
    v=r*(a+np.sinh(a))/16
    def integrate(b):
        t=CubicSpline(y,b,axis=1,bc_type="clamped").integrate(0,.5)
        return 4*CubicSpline(y,t,bc_type="clamped").integrate(0,.5)
    moment=integrate(v)
    value=integrate(q[0]*r)-L/5000
    section=[]
    for j in ygrid:
        for name,k in [("axis",0),("diagonal",j),("far_edge",n)]:
            i=ix[j,k]
            section.append(dict(n=n,L=L,line=name,index=j,y=f"{y[j]:.12f}",
                                r=f"{r[j,k]:.9f}",left=f"{8*x[i-1]:.10f}",
                                right=f"{8*x[i]:.10f}",midpoint=f"{a[j,k]:.10f}"))
    return section,dict(moment=f"{moment:.9f}",nodal=f"{value:.11f}",
                        min_index=int(ix.min()),max_index=int(ix.max()))

def main():
    checks=[];marg=[];layers=[];slices=[];iters=[]
    for n,L in CASES:
        q,cycles,d=solve(n,L)
        section,diagnostic=profiles(n,L,q)
        slices.extend(section)
        iters.append(dict(n=n,L=L,cycles=cycles,residual=f"{d:.9e}",**diagnostic))
        row,mm,ss=residual(n,L,q)
        checks.append(row);marg.extend(mm);layers.extend(ss)
        del q
        print(n,L,row["lb_nano"],row["ub_nano"],cycles,flush=True)
    for file,arr in [("continuous.csv",checks),("margins.csv",marg),
                     ("layers.csv",layers),("slices.csv",slices),("iterations.csv",iters)]:
        table(file,arr)

if __name__=="__main__":
    if "MOVIE_KERNELS" in os.environ:
        main()
    else:
        from build import run_one
        run_one("grid.py")
