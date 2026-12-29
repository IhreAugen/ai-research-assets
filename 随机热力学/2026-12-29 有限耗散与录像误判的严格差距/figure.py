"""Generate all illustrations from the accompanying tables."""
from pathlib import Path
import csv
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator,NullLocator,FuncFormatter
from matplotlib.lines import Line2D
BASE=Path(__file__).resolve().parent
mpl.rcParams.update({
    "font.family":"DejaVu Sans","mathtext.fontset":"dejavusans",
    "font.size":9.4,"xtick.labelsize":8.3,"ytick.labelsize":8.3,
    "axes.edgecolor":"#6b818f","axes.labelcolor":"#143346","text.color":"#143346",
    "axes.linewidth":.7,"axes.spines.top":False,"axes.spines.right":False,
    "axes.axisbelow":True,"xtick.color":"#385266","ytick.color":"#385266",
    "legend.fontsize":8.2,"legend.frameon":False,"pdf.fonttype":42,"lines.linewidth":1.8,
    "lines.solid_capstyle":"round","savefig.dpi":275,"figure.dpi":110})
ink,sea,rust,plum,sky='#153F60','#007970','#be4b17','#695099','#dce8ef'
def read(name):
    with (BASE/(name+'.csv')).open(encoding='utf8') as f:
        return list(csv.DictReader(f))
def col(rows,k):return np.array([float(row[k]) for row in rows])

def panels(names,height=2.82,space=.37):
    f,ax=plt.subplots(1,2,figsize=(7.06,height))
    f.subplots_adjust(left=.093,right=.973,top=.85,bottom=.20,wspace=space)
    for i,(a,title) in enumerate(zip(ax,names)):
        a.set_title('('+chr(97+i)+')  '+title,loc='left',color=ink,pad=9,
                    fontsize=10,fontweight='bold')
        a.grid(axis='y',color=sky,lw=.7)
        a.tick_params(length=3,pad=3)
    return f,*ax

def finish(fig,name,title):
    fig.savefig(BASE/(name+'.pdf'),metadata={'Creator':'figure.py','CreationDate':None,
                 'ModDate':None,'Title':title})
    fig.savefig(BASE/(name+'.png'),metadata={'Software':'figure.py'})
    plt.close(fig)

def logticks(ax,ticks,axis='x'):
    target=ax.xaxis if axis=='x' else ax.yaxis
    target.set_major_locator(FixedLocator(ticks))
    target.set_major_formatter(FuncFormatter(lambda v,k:f'{v:g}'))
    target.set_minor_locator(NullLocator())

def limits():
    fig,a,b=panels(['Fixed variance ratio $M=2$','Large variance ratio'],height=2.92)
    rows=read('bounds')
    t=col(rows,'a')
    area=col(rows,'area')
    up=np.minimum(col(rows,'block'),col(rows,'spectral'))
    low=np.maximum(col(rows,'pure'),col(rows,'ground'))
    a.set_xscale('log')
    a.set_yscale('log')
    a.plot(t,50*col(rows,'affinity'),color=rust,label='Affinity bound')
    a.plot(t,50*area,color=plum,lw=1.4,ls='--',label='Area bound')
    a.fill_between(t,50*low,50*up,color='#b3ddd8',alpha=.8)
    a.plot(t,50*up,color=ink,lw=1.55,label='New upper bound')
    a.plot(t,50*low,color=sea,lw=1.25,label='Ring witnesses')
    a.set(xlabel=r'Duration $a=\sigma T/4$',ylabel='Optimal error (%)',xlim=(.1,100),ylim=(.06,60))
    logticks(a,[.1,.3,1,3,10,30,100])
    logticks(a,[.1,.3,1,3,10,30],'y')
    a.legend(loc='lower left',handlelength=1.8,borderaxespad=.35,labelspacing=.28)
    data=read('crossover')
    for j,(m,c) in enumerate([(2,plum),(4,rust),(10,sea)]):
        d=[r for r in data if float(r['M'])==m]
        x=col(d,'2a_over_M')
        b.plot(x,col(d,'construction'),color=c,label='$M='+str(m)+'$',lw=1.65)
    b.plot(x,col(d,'ceiling'),color=ink,ls='--',label=r'$M\to\infty$',lw=1.4)
    b.axvline(1,lw=.8,color='#9bb0b9',ls=':')
    b.set(xscale='log',yscale='log',xlim=(.08,12),ylim=(.012,1.05),
          xlabel=r'Rescaled duration $x=T\sigma^2/V$',ylabel=r'Twice the error $B$')
    logticks(b,[.1,.25,.5,1,2,5,10])
    logticks(b,[.02,.05,.1,.2,.5,1],'y')
    b.legend(loc='lower left',labelspacing=.25,borderaxespad=.45,handlelength=1.8)
    b.annotate('transition',xy=(1,1/np.e),xytext=(1.6,.63),fontsize=8.3,
               arrowprops={'arrowstyle':'->','color':ink,'lw':.85})
    finish(fig,'limits','Fixed and increasing entropy variance')

def design():
    fig,a,b=panels(['How much can the clock hide?','A three-layer clock at $a=4$'],height=2.98,space=.36)
    D=read('benchmark')
    y=np.array([3.,2.,1.,0.])
    old=col(D,'affinity_percent_cap')
    ar=col(D,'area_percent_cap')
    lo=col(D,'smooth_percent_floor')
    hi=col(D,'upper_percent')
    for yy,l,h,f,o in zip(y,lo,hi,old,ar):
        a.plot([h,f],[yy,yy],color='#c5d5df',lw=1.5,zorder=1)
        a.plot([l,h],[yy,yy],color=sea,lw=5,zorder=4,solid_capstyle='butt')
        a.plot([l,h],[yy,yy],'|',color=sea,ms=8,mew=1.3,zorder=6)
        a.text(np.sqrt(l*h),yy-.16,f'{np.floor(l*100)/100:.2f}–{np.ceil(h*100)/100:.2f}',fontsize=8.15,
               color=sea,ha='center',va='top',fontweight='bold')
    a.plot(old,y,'o',mfc='white',mec=rust,mew=1.35,ms=5.2,zorder=3)
    a.plot(ar,y,'D',mfc='white',mec=plum,mew=1.25,ms=4.7,zorder=2)
    a.grid(False)
    a.set(xscale='log',xlim=(1.23,36.),yticks=y,yticklabels=['1','2','4','6'],
          xlabel='Worst optimal error (%)',ylabel='Duration $a$',ylim=(-.56,4.0))
    logticks(a,[1.5,2,3,5,8,12,20,30])
    a.legend(handles=[Line2D([],[],marker='o',ls='',mec=rust,mfc='white',mew=1.25,label='Affinity'),
                      Line2D([],[],marker='D',ls='',mec=plum,mfc='white',mew=1.15,label='Area'),
                      Line2D([],[],color=sea,lw=3,label='Bracket')],
             loc='upper left',ncol=3,fontsize=8.,handlelength=1.05,columnspacing=.8,handletextpad=.42)
    data=[r for r in read('design') if r['a']=='4']
    x=np.r_[.045,col(data,'end')]
    h=col(data,'density')
    for j,c in enumerate([ink,'#2e7796',sea,'#8caab4']):
        b.fill_between(x[j:j+2],0,h[j],color=c,alpha=.9,lw=0)
        b.text(np.sqrt(x[j]*x[j+1]),h[j]+.3,f'{h[j]:.2f}',ha='center',color=c,fontsize=8.4,bbox={'fc':'white','ec':'none','pad':.45})
    b.axhline(1,color='#3b5662',lw=.6,ls='--',zorder=0)
    b.annotate('14.9% of residence time\nin 1.31% of the ring',
        xy=(.14,8.1),xytext=(.27,8.8),fontsize=8.35,va='top',ha='left',color=ink,
        arrowprops={'arrowstyle':'->','color':ink,'lw':.9})
    b.set(xscale='log',xlim=(.045,12),ylim=(0,13),
          xlabel=r'Distance from center $|s|$',ylabel='Density / uniform density')
    logticks(b,[.05,.1,.2,.5,1,2,5,10])
    b.set_yticks([0,2,4,6,8,10,12])
    finish(fig,'witness','Fixed-data brackets and a calibrated clock')

def budget():
    fig,a,b=panels(['Low-frequency constraint','Long movies at $M=2$'],height=2.89)
    t=np.linspace(0,8,801)
    for q,c in [(0,ink),(2,sea),(5,rust)]:
        u=(q*q+4)/4*(1/(1+(t-q)**2)+1/(1+(t+q)**2))*2/np.pi/(1+t*t)
        y=np.r_[0,np.cumsum((u[:-1]+u[1:])*.005)]
        a.plot(t,y,color=c,label=('$q='+str(q)+'$' if q else r'Ceiling $q=0$'))
    a.set(xlim=(0,8),ylim=(0,1.04),xlabel=r'Frequency cutoff $Y$',ylabel='Cumulative budget fraction')
    a.legend(loc='lower right',borderaxespad=.45,handlelength=1.7)
    D=read('bounds')
    u=col(D,'a')
    w=u>=4
    factor=2*u[w]*np.e
    b.set_xscale('log')
    b.plot(u[w],factor*col(D,'affinity')[w],color=rust,label='Affinity bound',lw=1.6)
    b.plot(u[w],factor*col(D,'spectral')[w],color=ink,label='Spectral bound')
    b.plot(u[w],factor*col(D,'ground')[w],color=sea,label='Ring witness')
    b.axhline(1,color='#718895',ls='--',lw=.95)
    b.set(xlim=(4.1,120),ylim=(.85,3.6),xlabel=r'Duration $a$',ylabel=r'Normalized overlap $2\,{\rm e}\,a B$')
    logticks(b,[5,10,20,40,80])
    b.legend(loc='upper right',borderaxespad=.42,labelspacing=.35,handlelength=1.7)
    finish(fig,'budget','Frequency constraints and long-duration constants')
if __name__=='__main__':
    limits()
    design()
    budget()
