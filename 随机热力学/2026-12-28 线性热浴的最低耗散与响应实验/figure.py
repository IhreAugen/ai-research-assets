"""All panels are drawn from the supplied tables. Time is in visible relaxation units."""
import os
os.environ["SOURCE_DATE_EPOCH"]="1798416000"
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import NullLocator

ROOT=Path(__file__).resolve().parent
ink,gray,sea,red,ice,gold="#153957","#526f82","#007569","#b24026","#dfefef","#905605"
plt.rcParams.update({"font.family":"DejaVu Sans","mathtext.fontset":"dejavusans",
                     "pdf.fonttype":42,"font.size":8.4,"axes.linewidth":.65,
                     "text.color":ink,"axes.labelcolor":ink,"axes.edgecolor":gray,
                     "xtick.color":ink,"ytick.color":ink,"xtick.major.size":3,
                     "ytick.major.size":3,"axes.spines.top":False,"axes.spines.right":False,
                     "legend.frameon":False,"axes.labelpad":2})
diag=json.loads((ROOT/"diagnostics.json").read_text(encoding="utf-8"))
cert=json.loads((ROOT/"exact.json").read_text(encoding="utf-8"))


def data(stem):
    return np.genfromtxt(ROOT/(stem+".csv"),names=True,delimiter=",",dtype=None,encoding="utf-8")


def save(fig,name):
    fig.savefig(ROOT/(name+".pdf"),metadata={"CreationDate":None,"ModDate":None})
    fig.savefig(ROOT/(name+".png"),dpi=245)
    plt.close(fig)


def frame(names,h=2.28):
    fig,axes=plt.subplots(1,3,figsize=(7.,h))
    fig.subplots_adjust(left=.079,right=.98,wspace=.50,top=.84,bottom=.212)
    for ax,s in zip(axes,names):
        ax.set_title(s,loc="left",pad=6,fontsize=9.0,fontweight="bold")
        ax.tick_params(labelsize=7.8)
    return fig,*axes


def probes():
    fig,a,b,c=frame(["(a)  Same fluctuations","(b)  Force directions","(c)  One tilted force"])
    q=data("responses")
    passive=q[q["record"]=="passive"]
    full=q[q["record"]=="both"]
    t=full["t"]
    for tag,col,ls,name in [("R01",sea,"-",r"$R_{12}$"),("R11",red,"--",r"$R_{22}$")]:
        a.plot(t,(passive[tag]-full[tag])*100,ls,color=col,lw=1.8,label=name)
    a.axhline(0,lw=.8,color=gray)
    a.set(xlim=(0,1.6),ylim=(-4.9,1.1),xticks=[0,.5,1.,1.5],xlabel="Time after impulse",
          ylabel=r"$100\,\Delta R_{ij}$")
    a.legend(loc="lower right",fontsize=7.6,handlelength=1.5,borderpad=.1)
    E=cert["complete_data"]["rows"]
    v=np.array([float(x["interval"][0]) for x in E.values()])
    label=["None","First","Second","Both"]
    ys=np.arange(4)
    b.hlines(ys,v[0],v,color=ice,linewidth=7)
    for i,x in enumerate(v):
        col=[gray,sea,sea,red][i]
        b.plot(x,i,"o",color=col,ms=5)
        left=i>=1
        b.text(x+(-.045 if left else .05),i,f"{x:.3f}",va="center",ha="right" if left else "left",
               fontsize=7.6,color=ink)
    b.set(yticks=ys,yticklabels=label,xlabel=r"Minimum $\sigma$",xlim=(2.78,3.92),
          ylim=(-.5,3.6),xticks=[2.9,3.3,3.7])
    b.tick_params(axis="y",length=0,pad=2)
    b.spines["left"].set_visible(False)
    q=data("probe_angle")
    x=q["theta"]*180/np.pi
    c.axhline(v[3],color=red,lw=1.,ls="--")
    c.axhline(v[0],color=gray,lw=1.,ls=":")
    c.plot(x,q["cost"],color=sea,lw=1.7)
    angles=diag["passive"]["root_degrees"]
    c.plot(angles,[v[3]]*2,"o",color=red,ms=4)
    for xx in angles:
        c.text(xx,v[3]+.052,f"{xx:.1f}°",ha="center",fontsize=7.5,color=red)
    c.text(8,2.938,"Passive",color=gray,fontsize=7.3)
    c.set(xlim=(0,180),ylim=(2.82,4.01),xlabel="Angle (degrees)",ylabel=r"Minimum $\sigma$",
          xticks=[0,60,120,180],yticks=[2.9,3.2,3.5,3.8])
    save(fig,"directions")


def weak():
    fig,a,b,c=frame(["(a)  A weak signal","(b)  A sharp tolerance","(c)  Moving the rates"])
    w=data("scalar")
    x=w["r"]
    for key,ls,col,l in [("full","-",ink,1.85),("two_upper","-.",sea,1.65),
                         ("one","--",gold,1.2),("three_lower",":",red,2)]:
        a.loglog(x,w[key],ls,color=col,lw=l)
    a.text(1.65e-5,3.0,"Full curve",color=ink,fontsize=7.7)
    a.text(1.65e-5,.179,"Three, lower",color=red,fontsize=7.5)
    a.annotate("Two, upper",xy=(.00085,.00165),xytext=(1.6e-5,.012),fontsize=7.4,
               color=sea,arrowprops={"arrowstyle":"-","color":sea,"lw":.7})
    a.text(.0014,.00024,"One, exact",color=gold,fontsize=7.4)
    a.set(xlim=(1e-5,1),ylim=(1.e-5,35),xticks=[1e-5,1e-3,.1],
          yticks=[1e-4,1e-2,1],xlabel=r"Strength $r$",ylabel=r"Rate $\sigma$")
    a.xaxis.set_minor_locator(NullLocator())
    w=data("tolerance")
    for start,col,ls in [(.5,red,"-"),(.1,sea,"--")]:
        U=w[w["early"]==start]
        b.plot(100*U["relative"],U["lower"],ls,color=col,lw=1.8)
    s=diag["scalar"]
    b.scatter([100*s[k] for k in ("default_tolerance","optimal_band")],[0,0],
              color=[red,sea],zorder=3,s=14)
    b.text(2.3,.163,"Wider band",color=sea,fontsize=7.5)
    b.text(1.37,.027,"1.10%",color=red,fontsize=7.4)
    b.text(3.72,.012,"6.42%",color=sea,fontsize=7.4)
    b.set(xlim=(0,7.1),ylim=(-.012,.228),xlabel="Relative error (%)",ylabel=r"Lower bound on $\sigma$",
          xticks=[0,2,4,6],yticks=[0,.05,.1,.15,.2])
    f=data("placement")
    c.semilogx(f["latest"],100*f["tolerance"],color=sea,lw=1.9)
    c.axhline(100*s["limiting_tolerance"],color=gray,ls=":",lw=1.35)
    c.text(1.18,9.73,"Limit 9.38%",color=gray,fontsize=7.5)
    c.plot(10,100*s["optimal_band"],"o",color=sea,ms=4)
    c.text(11,5.1,r"$s_2=1.274$",color=sea,fontsize=7.5)
    c.set(xlim=(1,1e3),ylim=(-.25,10.8),xticks=[1,10,100,1000],yticks=[0,3,6,9],
          xlabel=r"Rate span $[1/b,b]$,  $b$",ylabel="Critical error (%)")
    c.xaxis.set_minor_locator(NullLocator())
    save(fig,"precision")


def limits():
    fig,a,b,c=frame(["(a)  One matrix reading","(b)  Two equal readings","(c)  Escaping rates"])
    v=data("weak")
    for name,col,ls in [("normal",red,"-"),("asymmetric",ink,"-."),("symmetric",sea,"--")]:
        w=v[v["model"]==name]
        a.loglog(w["amplitude"],w["value"],color=col,ls=ls,lw=1.7)
    a.text(1.7e-5,12.5,"Rotation",color=red,fontsize=7.4)
    a.text(1.7e-5,.24,"Mixed",color=ink,fontsize=7.4)
    a.text(.00095,.00032,"Symmetric",color=sea,fontsize=7.3)
    a.set(xlim=(1e-5,1),ylim=(1e-5,115),xticks=[1e-5,1e-3,.1],yticks=[1e-4,1e-2,1,100],
          xlabel="Amplitude",ylabel=r"Minimum $\sigma$")
    q=data("equal_pair")
    x=q["signal"]
    b.loglog(x,q["upper"]-q["lower"],color=ink,lw=1.8)
    b.loglog(x,q["upper"]-q["hidden"],color=red,lw=1.45,ls="--")
    b.text(1.4e-8,.31,"Total minus 9",color=ink,fontsize=7.5)
    b.text(1.65e-6,.00055,"Coupling cost",color=red,fontsize=7.5)
    b.set(xticks=[1e-8,1e-5,1e-2],yticks=[1e-4,1e-2,1],xlim=(1e-8,.01),ylim=(5.e-5,4),
          xlabel=r"Common reading $z$",ylabel=r"Excess rate")
    u=data("rates")
    c.loglog(u["t"],u["max_change"],"o-",ms=3.3,color=sea)
    c.loglog(u["t"],u["cost"]-u["kept_cost"],"s--",ms=3.3,color=ink)
    c.text(17,1.8,"Cost removed",color=ink,fontsize=7.5)
    c.text(5e3,.002,"Signal change",color=sea,fontsize=7.5)
    c.set(xlim=(6,1.6e10),ylim=(1e-11,18),xticks=[1e1,1e5,1e9],yticks=[1e-10,1e-6,1e-2,1],
          xlabel=r"Rate scale $t$",ylabel="Absolute change")
    for ax in (a,b,c):
        ax.xaxis.set_minor_locator(NullLocator())
    save(fig,"limits")


if __name__=="__main__":
    probes()
    weak()
    limits()
