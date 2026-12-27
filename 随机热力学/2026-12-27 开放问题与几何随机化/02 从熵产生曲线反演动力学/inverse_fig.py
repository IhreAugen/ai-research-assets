"""Rebuild the inverse problem figure from exact-recovery example and precision tests."""
from pathlib import Path
import os
for _key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[_key]='3'
import numpy as np
from inverse import chain,stationary,WEIGHTS
HERE=Path(__file__).resolve().parent
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
plt.rcParams.update({
    'font.family':'DejaVu Sans','mathtext.fontset':'stix','font.size':9.5,
    'axes.spines.top':False,'axes.spines.right':False,'axes.linewidth':.8,
    'xtick.direction':'out','ytick.direction':'out','legend.frameon':False,
    'axes.labelsize':10.5, 'axes.labelcolor':'#192e40','axes.edgecolor':'#405566',
    'xtick.color':'#334856','ytick.color':'#334856','text.color':'#192e40',
    'axes.titleweight':'bold','axes.titlesize':9.7,
    'pdf.fonttype':42,'ps.fonttype':42,'savefig.dpi':200,
    'lines.linewidth':1.6
})
navy,teal,orange,ice,grey='#17344b','#007C79','#B7441A','#DEF1ED','#748590'
def panels(titles,size=(7.05,2.8)):
    fig,ax=plt.subplots(1,len(titles),figsize=size,constrained_layout=True)
    for i,(a,title) in enumerate(zip(ax,titles)):
        a.set_title('('+chr(97+i)+')  '+title,loc='left',pad=6.5)
        a.tick_params(length=3,pad=3,labelsize=8.6)
        a.grid(axis='y',color='#d5dfe1',lw=.55,zorder=-5)
        a.set_axisbelow(True)
    return fig,ax
def save(fig,name):
    for ext in ('pdf','png'):fig.savefig(HERE/(name+'.'+ext),bbox_inches='tight',pad_inches=.04,facecolor='white')
    plt.close(fig)

def run():
    W=chain(WEIGHTS[4])
    p=np.array(stationary(W),dtype=float).ravel()
    P=np.array(W,dtype=float)
    F=np.diag(p)@P
    G=F@P
    vals=np.linspace(0,1,301)
    X=F[None,:,:]+(G-F)[None,:,:]*vals[:,None,None]
    curve=np.sum(X*np.log(X/X.transpose(0,2,1)),axis=(1,2))
    fig,(a,b)=panels(('One reported number','Matching the directions on each link'),(7.2,2.9))
    tagged=(1-vals)*curve[0]+vals*curve[-1]
    a.fill_between(vals,curve,tagged,color=ice)
    a.plot(vals,tagged,color=grey,ls='--',lw=1.6,label='lag recorded')
    a.plot(vals,curve,color=teal,lw=2.,label='lag hidden')
    a.set(xlabel=r'probability $z$ of a two-step interval',ylabel='nats per record',xlim=(0,1),ylim=(0,.226))
    a.legend(loc='upper right',fontsize=8.1)
    # Distinct current magnitudes pair forward and reverse poles.
    flux=F-F.T
    ratio=G/F
    for i in range(4):
        for j in range(4):
            if flux[i,j]<=0:continue
            x=[ratio[i,j],ratio[j,i]]
            y=[flux[i,j],-flux[i,j]]
            b.plot(x,y,color='#a4b8bf',lw=.9,zorder=1)
            for k,(ii,jj) in enumerate(((i,j),(j,i))):
                b.plot(x[k],y[k],marker='o' if not k else 's',ms=4.9,color=teal if not k else orange)
                dx,dy={ (1,2):(4,-10),(1,3):(4,-8),(0,3):(-15,-2),(2,1):(4,-4),(3,1):(4,1),(3,0):(-14,-4),(2,3):(-14,1)}.get((ii,jj),(4,2 if y[k]>0 else -1))
                b.annotate(f'{ii+1}{jj+1}',xy=(x[k],y[k]),xytext=(dx,dy),textcoords='offset points',fontsize=7.5)
    b.axhline(0,color=navy,lw=.7,zorder=0)
    b.set(xlabel=r'ratio $G_{ij}/F_{ij}$',ylabel=r'current $F_{ij}-F_{ji}$',xlim=(.45,3.08),ylim=(-.067,.071))
    save(fig,'paired_fluxes')
    arows=np.genfromtxt(HERE/'conditioning.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(3.42,2.36),constrained_layout=True)
    ax.plot(arows['dimension'],arows['log10_Finv'],lw=1.35,color=teal,marker='o',ms=4.5,mfc='white',mew=1.2)
    for i,d in enumerate(arows['dimension']):
        ax.annotate(r'$n=%d$'%arows['n'][i],xy=(d,arows['log10_Finv'][i]),xytext=(4,-10) if i<6 else (-23,1),textcoords='offset points',fontsize=8.)
    ax.set(xlim=(0,78),ylim=(0,108),xlabel=r'number of rate parameters $n(n-1)$',ylabel=r'$\log_{10}\|J^{-1}\|_{\rm F}$')
    ax.grid(axis='y',color='#d5dfe1',lw=.55)
    save(fig,'precision')
if __name__=='__main__':run()
