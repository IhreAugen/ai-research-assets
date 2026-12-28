"""Plot numerical and certified quantities separately, using the generated tables."""
import os
os.environ["SOURCE_DATE_EPOCH"]="1798416000"
import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT=Path(__file__).resolve().parent
ink,steel,sea,red,mist,gold="#123753","#4a7087","#00746c","#bb4628","#dcecfa","#a26002"
plt.rcParams.update({"font.family":"DejaVu Sans","mathtext.fontset":"dejavusans",
                     "pdf.fonttype":42,"font.size":8.4,"axes.linewidth":.6,
                     "text.color":ink,"axes.labelcolor":ink,"axes.edgecolor":steel,
                     "xtick.color":ink,"ytick.color":ink,"xtick.major.size":3,
                     "ytick.major.size":3,"axes.spines.top":False,"axes.spines.right":False,
                     "legend.frameon":False,"axes.labelpad":2})


def data(name):
    return np.genfromtxt(ROOT/(name+".csv"),names=True,delimiter=",",dtype=None,encoding="utf-8")


def save(fig,name):
    fig.savefig(ROOT/(name+".pdf"),metadata={"CreationDate":None,"ModDate":None})
    fig.savefig(ROOT/(name+".png"),dpi=246)
    plt.close(fig)


def title(ax,s):
    ax.set_title(s,loc="left",pad=6,fontsize=9.1,fontweight="bold")


def blind():
    fig,(a,b,c)=plt.subplots(1,3,figsize=(7.,2.24))
    fig.subplots_adjust(left=.077,right=.982,wspace=.53,top=.843,bottom=.216)
    q=data("blind")
    x=q["t"]
    d=np.log(1.5)
    stops=np.array([d,d+np.log(4/3),d+np.log(2)])
    heights=1e3*np.interp(stops,x,q["signal"])
    a.fill_between(x,0,1e3*q["signal"],where=(x>=d)&(x<=stops[-1]),color=mist)
    a.plot(x,q["signal"]*1e3,color=ink,lw=1.7)
    a.plot(stops[[0,2]],heights[[0,2]],"o--",color=red,lw=1.2,ms=4.5,zorder=4)
    a.scatter(stops[1],heights[1],marker="D",s=23,color=sea,zorder=5)
    a.text(.74,9.8,"equal ends",ha="center",color=red,fontsize=8)
    for t in stops[[0,2]]:
        a.vlines(t,0,heights[0],lw=.7,colors=red,linestyles=":")
    a.set(xlabel="Time since reading",ylabel=r"Old signal  $10^3 g$",ylim=(0,18),
          xlim=(0,1.6),xticks=[0,.4,.8,1.2,1.6],yticks=[0,5,10,15])
    title(a,"a   Memory remains")
    b.axvline(d,color=steel,lw=.9,ls=":")
    b.plot(x,q["two"]*1e6,color=sea,lw=1.6)
    b.plot(x,q["one"]*1e6,color=red,lw=1.5,ls="--")
    b.scatter(d,0,color=red,s=25,clip_on=False,zorder=5)
    b.scatter(d,2e6/533269,color=sea,marker="D",s=21,zorder=5)
    b.text(.56,26,"Two holds",color=sea,fontsize=8)
    b.text(.62,2.5,"One",color=red,fontsize=8)
    b.set(xlabel=r"Delay  $d$",ylabel=r"Work gain  $10^6 \Delta W$",ylim=(0,32),
          xlim=(.14,1.25),xticks=[.2,.4,.6,.8,1,1.2])
    title(b,"b   Work can vanish")
    z=data("lag")
    for n,k,fmt in [(2,red,"o"),(3,sea,"D"),(4,steel,"s")]:
        v=z[z["m"]==n]
        c.plot(v["lag"],v["delay"],color=k,lw=1.15,marker=fmt,ms=3.5)
        c.text(1.75,v["delay"][4]+(.024 if n!=4 else -.069),f"{n} rates",color=k,fontsize=8)
    c.set(xlabel=r"Age of old reading  $s$",ylabel=r"Zero of gain  $d_*$",
          xlim=(-.08,4.15),ylim=(0,.48),xticks=[0,1,2,3,4],yticks=[0,.2,.4])
    title(c,"c   Moving the reading")
    save(fig,"memory")


def timeplot():
    fig,(a,b)=plt.subplots(1,2,figsize=(7.,2.55),gridspec_kw={"width_ratios":[1.55,1]})
    fig.subplots_adjust(left=.087,bottom=.207,right=.977,top=.85,wspace=.38)
    q=data("timing_curve")
    j=json.loads((ROOT/"timing.json").read_text())
    u=j["adaptive"]["achieved"][0]/j["scale"]
    v=j["continuous"]["recent"][1]/j["scale"]
    a.axhspan(v,u,color="#f1c880",alpha=.95)
    a.axhline(u,color=gold,lw=1.4)
    a.axhline(v,color=steel,lw=.8,ls="--")
    x=q["t"]
    for key,label,k,style in [("both","Both readings",sea,"-"),("recent","Latest only",ink,"--")]:
        a.plot(x,q[key],color=k,lw=1.7,ls=style)
        i=np.argmax(q[key])
        a.scatter(x[i],q[key][i],color=k,s=22,zorder=5)
    a.text(.072,.2741,"Early or late by magnitude",color=gold,fontsize=8)
    a.text(.0045,.265,"Continuous, latest only",color=steel,fontsize=8)
    a.text(.022,.242,"Both readings",color=sea,fontsize=8)
    a.text(.036,.212,"Latest only",color=ink,fontsize=8)
    a.set(xscale="log",xlim=(.002,2.05),xticks=[.003,.01,.035,.1,.3,1.,2.],
          xticklabels=[".003",".01",".035",".1",".3","1","2"],
          yticks=[.21,.23,.25,.27],ylim=(.207,.28),
          xlabel="Middle time in a two-hold protocol",ylabel=r"Mean work  $(k_{\rm B}T)$")
    a.minorticks_off()
    title(a,"a   A fixed time misses part of the gain")
    h=json.loads((ROOT/"menu.json").read_text())
    scale=int(h["coordinate_scale"])
    with (ROOT/"menu_hull.csv").open(encoding="utf8") as f:
        points=np.array([(int(v["x_scaled"])/scale,int(v["y_scaled"])/scale) for v in csv.DictReader(f)])
    b.fill(*points.T,color="#ddecf1")
    b.plot(*np.vstack([points,points[0]]).T,lw=1.1,color=steel,ls=(0,(3,2)))
    b.plot(np.r_[0,q["x"],0],np.r_[0,q["y"],0],color=sea,lw=1.8)
    b.plot(np.r_[0,-q["x"],0],np.r_[0,-q["y"],0],color=sea,lw=.8)
    for t,k,dx,dy,name in [(.035,red,-.168,-.007,"Early"),(1.05,ink,-.033,.112,"Late")]:
        j=np.argmin(abs(x-t))
        h0,h1=q["x"][j],q["y"][j]
        b.scatter(h0,h1,s=22,c=k,zorder=5)
        b.text(h0+dx,h1+dy,name,fontsize=8.2,color=k)
    b.plot(0,0,"o",color=steel,ms=2.5)
    b.set(xticks=[-.2,0,.2],yticks=[-.2,0,.2],xlabel="Latest coefficient",ylabel="Old coefficient",
          xlim=(-.24,.24),ylim=(-.25,.25))
    title(b,"b   Choice by projection")
    save(fig,"clocks")


def schedule():
    fig,(a,b,c)=plt.subplots(1,3,figsize=(7.,2.37))
    fig.subplots_adjust(left=.079,bottom=.208,right=.977,top=.85,wspace=.52)
    q=data("directions")
    a.scatter(q["angle"]/np.pi,q["choice"],color=sea,s=1.2,edgecolors="none")
    a.set(xlim=(0,1),ylim=(-.06,1.54),xticks=[0,.5,1.],
          xlabel=r"Record angle  $\theta/\pi$",ylabel=r"Selected time  $t$")
    title(a,"a   Which time wins?")
    u=data("levels")
    b.axhline(0,color=steel,lw=.6,ls=":")
    for name,color in [("recent",ink),("old",red)]:
        v=u[name]
        b.plot(np.r_[0,u["time"],2],np.r_[0,v,0],color=color,lw=1.4,clip_on=False)
    b.text(.9,.65,"Latest",color=ink)
    b.text(.43,-.38,"Old innovation",color=red,fontsize=7.5)
    b.set(xlim=(-.04,2.04),xticks=[0,1,2],ylim=(-.9,.94),
          xlabel="Time after delay",ylabel="Control coefficient")
    title(b,"b   Continuous optimum")
    grid=data("grids")
    for key,color,symbol in [("both",sea,"D"),("recent",ink,"o")]:
        t=grid[grid["record"]==key]
        c.loglog(t["n"],t["gap"],color=color,lw=1.3,marker=symbol,ms=3)
        c.loglog(t["n"][-5:],t["leading"][-5:],ls="--",color=color,lw=.9)
    c.text(4,.18,"Both",color=sea,fontsize=8)
    c.text(1.4,.0016,"Latest",color=ink,fontsize=8)
    c.set(xticks=[1,16,256],xticklabels=["1","16","256"],ylim=(2.7e-6,.45),
          yticks=[1e-5,1e-3,.1],xlabel="Number of holds",ylabel="Work lost")
    c.minorticks_off()
    title(c,"c   Grid error")
    save(fig,"resolution")


if __name__=="__main__":
    blind()
    timeplot()
    schedule()
