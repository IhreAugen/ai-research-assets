from bolza import *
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
from matplotlib.colors import LinearSegmentedColormap

def field(a,Z):
    x,y=np.meshgrid(np.linspace(-1,1,501),np.linspace(-1,1,501))
    r=x*x+y*y
    z=1-r
    X=x*np.sqrt(np.maximum(2-r,0))
    Y=y*np.sqrt(np.maximum(2-r,0))
    K=-Z*np.sqrt(np.maximum((1-X**2)*(1-Y**2)*(1-z**2),0))
    K[r>1]=np.nan
    cm=LinearSegmentedColormap.from_list('curv',[navy,teal,'#95CEBA','#FFDF95'])
    im=a.imshow(K,origin='lower',interpolation='nearest',extent=(-1,1,-1,1),vmin=-20,vmax=0,cmap=cm,rasterized=True)
    a.set(xlim=(-1.08,1.08),ylim=(-1.08,1.08))
    a.set_aspect('equal')
    a.axis('off')
    for i in (0.,.5,1.,1.5):
        a.plot(np.cos(i*pi),np.sin(i*pi),'o',mfc='white',mec=orange,ms=3.4,mew=1.)
    a.plot(0,0,'o',mfc='white',mec=orange,ms=3.4,mew=1.)
    return im

def draw():
    f=np.load(HERE/'bolza_spectrum.npz')
    systems=[(f[f'degree{i}'],f[f'mass{i}'],f[f'b{i}']) for i in range(2)]
    data=np.genfromtxt(HERE/'bolza_kz.csv',delimiter=',',names=True)
    ref=.51986038541995901150
    _,Z,var=kz_values(8,64)
    fig,(a,b)=panels(('Curvature on the quotient','Kawazumi–Zhang invariant'),(7.,2.8))
    im=field(a,Z)
    cb=fig.colorbar(im,ax=a,ticks=[-20,-15,-10,-5,0],shrink=.74,pad=.03)
    cb.set_label(r'$K_\beta$',rotation=0,labelpad=10)
    ix=(data['L']>5)&(data['L']%2==0)
    xx=data['L'][ix]
    err=ref-data['KZ_partial'][ix]
    b.loglog(xx,err,color=teal,lw=1.9,marker='o',ms=3.4,mfc='white',markevery=4)
    b.loglog(xx,.11/xx**2,ls=':',color=grey,lw=1.)
    b.annotate(r'$L^{-2}$ guide',xy=(32,.11/32**2),xytext=(9,.000025),fontsize=9.,arrowprops=dict(arrowstyle='-',color=grey))
    b.set(xlabel=r'maximum harmonic degree $L$',ylabel=r'$\varphi_{\rm ref}-\varphi_L$')
    save(fig,'bolza_geometry')
    fig,(a,b)=panels(('A lower bound at every time','Short-time curvature correction'),(7.05,2.83))
    T=np.geomspace(.0001,5.,240)
    base=normalized(systems,0.,64,T)
    a.semilogx(T,base,color=teal,lw=2.0,label='canonical area')
    a.semilogx(T,1/(1+4*pi*T),color=navy,ls='--',label='topological bound')
    a.fill_between(T,1/(1+4*pi*T),base,color=ice)
    a.set(xlabel=r'observation time $T$',ylabel='mean excess kurtosis',xlim=(T.min(),T.max()),ylim=(0,1.045))
    a.legend(loc='lower left',fontsize=8.2)
    t=np.geomspace(.0001,.23,75)
    rows=[]
    for cut,color,dashes in [(24,orange,(2,2)),(64,teal,None)]:
        net=np.array([normalized(systems,v/6,cut,[v])[0] for v in t])
        v0=normalized(systems,0.,cut,t)
        change=(v0-net)/t**2
        if dashes:
            b.semilogx(t,change,color=color,lw=1.5,label=f'$L={cut}$',dashes=dashes,zorder=3)
        else:b.semilogx(t,change,color=color,lw=2.,label=f'$L={cut}$')
        rows.extend(zip(np.full_like(t,cut,dtype=int),t,v0,net,change))
    b.axhline(var/9,ls=':',color=navy,lw=1.15)
    b.axhline(0.,color=grey,lw=.7)
    b.text(.0035,var/9+.08,'curvature variance / 9',fontsize=8.4)
    b.set(xlabel=r'observation time $T$',ylabel=r'$(\mathcal{N}_1-\mathcal{N}_{r_T})/T^2$',xlim=(t.min(),t.max()),ylim=(-.27,3.98))
    b.legend(loc='lower left',fontsize=8.1)
    save(fig,'bolza_clock')
    with (HERE/'bolza_plot.csv').open('w',encoding='utf8',newline='') as fh:
        wr=csv.writer(fh);wr.writerow(['cut','t','canonical','retimed','gain_over_tsq']);wr.writerows(rows)
if __name__=='__main__':draw()
