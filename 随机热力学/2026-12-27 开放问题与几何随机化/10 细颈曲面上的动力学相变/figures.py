"""Generate publication figures from exact limiting formulas and stored FEM rows."""
from verify import table,np,Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import NullLocator

root=Path(__file__).resolve().parent
ink='#163653';green='#007569';orange='#BE511C';gold='#AE7503';violet='#6949A1'
plt.rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'dejavusans',
    'font.size':10.5,'axes.labelsize':11,'axes.titlesize':11,'axes.titleweight':'bold',
    'axes.titlecolor':ink,'axes.edgecolor':'#657884','axes.labelcolor':ink,
    'axes.spines.top':False,'axes.spines.right':False,'axes.linewidth':.8,
    'xtick.color':'#344d61','ytick.color':'#344d61','xtick.labelsize':9,'ytick.labelsize':9,
    'xtick.direction':'out','ytick.direction':'out','legend.frameon':False,
    'legend.fontsize':9.0,'pdf.fonttype':42,'ps.fonttype':42,'savefig.pad_inches':.035})
def save(f,name):
    f.savefig(root/(name+'.pdf'),bbox_inches='tight')
    f.savefig(root/(name+'.png'),bbox_inches='tight',dpi=185)
    plt.close(f)
def common(A,t):
    for ax,title in zip(A,t):
        ax.set_title(title,loc='left',pad=8)
        ax.grid(axis='y',c='#d5dfe6',lw=.65,zorder=-3)
        ax.set_axisbelow(True)

fig,A=plt.subplots(1,3,figsize=(9.5,2.95))
fig.subplots_adjust(left=.06,right=.99,bottom=.22,top=.86,wspace=.36)
common(A,[r'(a)  Dominant state',r'(b)  Cost per time',r'(c)  Winding events'])
ax=A[0];ax.grid(False)
x=np.linspace(0,1.9,401)
ax.fill_between(x,np.maximum(.5,x-.5),1.5,color='#F7D9BE')
ax.fill_between([0,1],[0,0],[.5,.5],color='#DEE7F1')
ax.fill_between([1,1.9],[0,0],[.5,1.4],color='#BDE4DC')
ax.plot([0,1,1.9],[.5,.5,1.4],color=ink,lw=1.45);ax.plot([1,1],[0,.5],color=ink,lw=1.45)
ax.text(.42,.97,'arms',ha='center',color='#8A3C10',weight='bold')
ax.text(.44,.2,'bulk',ha='center',color=ink,weight='bold')
ax.text(1.49,.25,'waist',ha='center',color=green,weight='bold')
ax.set(xlim=(0,1.9),ylim=(0,1.5),xlabel=r'waist field $|a|$',ylabel=r'arm field $|b|$',
       xticks=[0,.5,1,1.5],yticks=[0,.5,1,1.5])
ax=A[1]
x=np.linspace(0,1.35,251);f=np.where(x<.5,x/2,x**2/2+1/8)
ax.axvline(.5,ymax=.67,ls=':',lw=1,c='#5C7587')
ax.plot(x,f+x/2,color=green,lw=2.2,label='winding only')
ax.plot(x,f,color=orange,lw=2.2,label='traversal only')
ax.set(xlim=(0,1.35),ylim=(0,1.8),xlabel='absolute physical speed',xticks=[0,.5,1],yticks=[0,.5,1,1.5])
ax.legend(loc='upper left',handlelength=1.6,borderaxespad=.1,frameon=True,framealpha=1,edgecolor='white')
ax=A[2]
x=np.linspace(.08,5.1,500)
ax.semilogy(x,.25/np.sinh(x/2)**2,c=green,lw=2.2,label='returns')
ax.semilogy(x,.25/np.cosh(x/2)**2,c=orange,lw=2.2,label='traversals')
ax.set(xlim=(0,5.1),ylim=(.004,120),xlabel=r'winding magnitude $|y|$',
       xticks=[0,1,2,3,4,5],yticks=[.01,.1,1,10,100])
ax.yaxis.set_minor_locator(NullLocator())
ax.legend(loc='upper right',handlelength=1.6,borderaxespad=.1)
save(fig,'phase')

A8=table('adapted',360)
P8=table('profile',300)
fig,axs=plt.subplots(1,3,figsize=(9.8,3.60))
fig.subplots_adjust(left=.055,right=.99,bottom=.32,top=.87,wspace=.36)
common(axs,[r'(a)  Waist current',r'(b)  Traversal current',r'(c)  Cumulant ratio'])
k=np.linspace(-1.5,1.5,500)
g=np.cosh(.6)/(2*np.pi)
den=np.hypot(k,4*g)
axs[0].plot(k,(1+k/den)/4,color=ink,lw=2.1)
axs[1].plot(k,np.sinh(1.2)/(4*np.pi**2*den),color=ink,lw=2.1)
u=np.linspace(.05,6,401)
axs[2].plot(u,(1+6*u/np.sinh(2*u))/4,color=ink,lw=2.1)
axs[2].axhline(.25,ls=':',lw=1,c='#8595a2')
styles=[(.03,orange,'s'),(.001,violet,'^'),(1e-5,gold,'D'),(1e-6,green,'o')]
items=[Line2D([0],[0],lw=2.1,color=ink,label=r'limit $\ell\to0$')]
for ell,color,marker in styles:
    P=[z for z in P8 if z['n']==8 and z['ell']==ell]
    D=[z for z in A8 if z['n']==8 and z['ell']==ell]
    kw=dict(color=color,marker=marker,lw=0,ms=4.5,mfc='white',mew=1.0)
    if ell==1e-6: kw.update(ms=3.6,mfc=color)
    for ax,key in zip(axs[:2],['waist','traverse']):
        ax.plot([z['kappa'] for z in P][::2],[z[key] for z in P][::2],**kw)
    axs[2].plot([z['u'] for z in D],[z['ratio'] for z in D],**kw)
    label=r'$\ell=0.03$' if ell==.03 else r'$\ell=10^{'+str(int(np.log10(ell)))+r'}$'
    items.append(Line2D([0],[0],label=label,**kw))
axs[0].set(xlim=(-1.61,1.61),ylim=(-.01,.80),xticks=[-1.5,0,1.5],yticks=[0,.25,.5,.75],
           xlabel=r'detuning $\kappa$',ylabel=r'$\ell q$')
axs[1].set(xlim=(-1.61,1.61),ylim=(0,.055),xticks=[-1.5,0,1.5],yticks=[0,.01,.02,.03,.04,.05],
           xlabel=r'detuning $\kappa$',ylabel=r'$I/\sqrt{\ell}$')
axs[2].set(xlim=(0,6.25),ylim=(0,1.02),xticks=[0,2,4,6],yticks=[0,.25,.5,.75,1],
           xlabel=r'duration $u=T\sqrt{\ell/(\pi A)}$',ylabel=r'$\kappa_4/\kappa_2$')
fig.legend(handles=items,loc='lower center',bbox_to_anchor=(.52,-.01),frameon=False,ncol=5,
           columnspacing=1.7,fontsize=10,handlelength=1.6,handletextpad=.45)
save(fig,'genus-two')

# Same trajectory preparation, different detectors and endpoint filters.
from gates import local_moment,shape
G8=table('gates',1080)
fig,A=plt.subplots(1,3,figsize=(9.7,3.24))
fig.subplots_adjust(left=.055,right=.99,bottom=.29,top=.86,wspace=.39)
common(A,[r'(a)  Counted fraction',r'(b)  Cumulant ratio',r'(c)  Endpoint selection'])
ax=A[0]
r=np.linspace(-1.,1.,801)
ax.axvspan(-.5,.5,lw=0,color='#e9f4f2',zorder=-2)
ax.plot(r,.5*shape(9*(r+.5)+.5)+.5*shape(9*(r-.5)+.5),color=green,lw=2)
ax.plot(r,.5+.5*np.sign(r)*shape(9*abs(r)),color=orange,lw=2,linestyle='--')
ax.text(0,1.075,'waist',ha='center',color=green,fontsize=9)
ax.text(-.77,1.075,'bulk',ha='center',color=ink,fontsize=9)
ax.text(.77,1.075,'bulk',ha='center',color=ink,fontsize=9)
ax.set(xlim=(-1.,1.),ylim=(-.06,1.23),xticks=[-1,-.5,0,.5,1],yticks=[0,.5,1],
       xlabel=r'position $r/w$',ylabel=r'primitive $P$')
u=np.geomspace(.12,6.,400)
m2,m4=local_moment(2),local_moment(4)
spec=[('split',green,'o','split',u*0+.25),
      ('fixed',orange,'^','central',(u/16+m4-1.5*m2**2*(1-np.exp(-2*u)))/(u/4+m2)),
      ('bridge',ink,'s','central, both endpoints in bulk',(1+6*u/np.sinh(2*u))/4)]
hs=[]
ax=A[1]
for label,col,mk,name,yy in spec:
    ax.plot(u,yy,c=col,lw=2)
    P=[z for z in G8 if z['n']==8 and z['ell']==1e-6 and z['kind']==label]
    ax.plot([z['u'] for z in P],[z['ratio'] for z in P],lw=0,c=col,marker=mk,
            mfc='white',mew=1,ms=4.7)
    hs.append(Line2D([0],[0],lw=2,c=col,marker=mk,mfc='white',mew=1,ms=4.7,label=name))
ax.set(ylim=(0,1.05),yticks=[0,.25,.5,.75,1],ylabel=r'$\kappa_4/\kappa_2$')
ax=A[2]
ax.plot(u,(1+np.exp(-2*u))/4,c=ink,lw=2)
ax.axhline(.25,ls=':',lw=1,c='#8595a2')
ax.plot([z['u'] for z in P],[z['proba'] for z in P],lw=0,c=ink,marker='s',mfc='white',mew=1,ms=4.7)
ax.set(ylim=(.228,.467),yticks=[.25,.3,.35,.4,.45],ylabel=r'$\mathcal{P}_{00}$')
for ax in A[1:]:
    ax.set_xscale('log')
    ax.set(xlim=(.114,6.72),xlabel=r'duration $u$',xticks=[.15,.35,1,2,5])
    ax.set_xticklabels(['.15','.35','1','2','5'])
    ax.xaxis.set_minor_locator(NullLocator())
fig.legend(handles=hs,loc='lower center',bbox_to_anchor=(.5,-.014),frameon=False,ncol=3,
           columnspacing=2.,fontsize=10,handlelength=1.9,handletextpad=.6)
save(fig,'detectors')

# Asymptotic location of the response and the explicit local control.
RR=[x for x in table('rounding',30) if x['n']==8]
CC=[x for x in table('control',1080) if x['n']==8 and x['u']==1 and x['kind']=='bridge']
DD=[x for x in G8 if x['n']==8 and x['u']==1 and x['kind']=='bridge']
fig,A=plt.subplots(1,3,figsize=(9.9,3.28))
fig.subplots_adjust(left=.06,right=.99,bottom=.27,top=.85,wspace=.4)
common(A,[r'(a)  Driven midpoint',r'(b)  Entropy loss',r'(c)  Retained counts'])
iv=np.array([1/np.log(1/x['ell']) for x in RR])
ell0=np.array([x['ell'] for x in CC])
ax=A[0]
ax.axhline(2/np.pi**2,c=ink,ls='--',lw=1.6)
ax.text(.29,.211,r'$8/(\pi A)$',ha='right',va='bottom',fontsize=9.5,c=ink)
ax.plot(iv,[x['midpoint_first'] for x in RR],lw=1.55,c=violet,marker='D',ms=4,mfc='white')
ax.set(xlim=(0,.301),ylim=(.02,.247),xticks=[0,.1,.2,.3],yticks=[.05,.1,.15,.2],
       xlabel=r'$1/\log(1/\ell)$',ylabel=r'$(a_{\rm mid}-1)/[\ell\,\log(1/\ell)]$')
ax=A[1]
ax.loglog(ell0,[x['entropy_loss_scaled']*x['eps'] for x in CC],lw=1.75,c=green,marker='o',
          ms=4.8,mfc='white')
ax.loglog(ell0,.013*ell0,ls='--',lw=1.5,c=ink)
ax.text(3.6e-4,1.6e-6,'unit slope',fontsize=9,c=ink,ha='left',rotation=28)
ax.set(xlim=(6e-7,.055),ylim=(6e-9,.0025),xticks=[1.e-6,1.e-4,1.e-2],yticks=[1e-8,1e-6,1e-4],
       xlabel=r'waist length $\ell$',ylabel=r'$\Lambda-\mu$')
ax.xaxis.set_minor_locator(NullLocator());ax.yaxis.set_minor_locator(NullLocator())
ax=A[2]
ax.axhline((1+6/np.sinh(2))/4,ls='--',lw=1.5,c=ink,label='limit')
for dat,col,mk,name in [(DD,orange,'s','exact tilt'),(CC,green,'o','local force')]:
    ax.semilogx(ell0,[x['ratio'] for x in dat],lw=1.3,c=col,marker=mk,ms=4.6,
                mfc='white',label=name)
ax.set(xlim=(6e-7,.055),ylim=(.521,.68),xticks=[1.e-6,1.e-4,1.e-2],yticks=[.55,.6,.65],
       xlabel=r'waist length $\ell$',ylabel=r'$\kappa_4/\kappa_2$  at $u=1$')
ax.xaxis.set_minor_locator(NullLocator())
ax.legend(loc='lower left',frameon=False,fontsize=8.6,handlelength=1.65,handletextpad=.5)
save(fig,'local-drive')

P8=[x for x in table('parity',720) if x['n']==8]
fig,A=plt.subplots(1,3,figsize=(9.9,3.63))
fig.subplots_adjust(left=.062,right=.99,bottom=.32,top=.85,wspace=.38)
common(A,[r'(a)  Applied drift',r'(b)  Local drive',r'(c)  Exact driven law'])
ax=A[0]
r=np.linspace(-1.,1.,701)
ell=1e-4
w=np.arcsinh(1./np.sinh(ell/2))
a=1.-np.sqrt(ell)/np.pi
y=np.arctan(np.sinh(w*r))
ax.axvspan(-.5,.5,lw=0,color='#e9f4f2',zorder=-2)
ax.plot(r,-a*np.tan(a*y)/np.cosh(w*r),c=violet,lw=2.1)
ax.plot(r,a/np.cosh(w*r),c=ink,lw=2.1)
ax.text(-.57,.55,'radial',ha='center',fontsize=9,color=violet)
ax.text(.58,.25,'angular',ha='center',fontsize=9,color=ink)
ax.set(xlim=(-1.,1.),ylim=(-1.,1.09),xticks=[-1,-.5,0,.5,1],yticks=[-1,-.5,0,.5,1],
       xlabel=r'position $r/w$',ylabel=r'orthonormal component')
styles=[(.03,orange,'s'),(.001,violet,'^'),(1e-6,green,'o')]
hs=[Line2D([0],[0],lw=1.7,color=ink,label=r'limit $\ell\to0$')]
for i,tag in enumerate(['local','driven']):
    ax=A[1+i]
    ax.plot([0,1],[1,0],c=ink,lw=1.7)
    for ell,col,mk in styles:
        dat=[z for z in P8 if z['ell']==ell and z['kind']==tag]
        label=r'$\ell=0.03$' if ell==.03 else r'$\ell=10^{'+str(int(np.log10(ell)))+r'}$'
        sym=dict(color=col,marker=mk,ms=4.7,mfc='white',mew=1.0)
        if ell==1e-6: sym.update(ms=3.9,mfc=col,mew=.5)
        ax.plot([z['parity']**2 for z in dat],
                [4*z['k2']*(1-4*z['mean']) for z in dat],lw=.8,**sym)
        if i==0:
            hs.append(Line2D([0],[0],lw=.8,label=label,**sym))
    ax.set(xlim=(-.05,1.03),ylim=(0,1.66),xticks=[0,.25,.5,.75,1],yticks=[0,.5,1,1.5],
           xlabel=r'parity squared $p^2$',ylabel=r'$4\,\mathrm{Var}(J)\,(1-4d)$')
fig.legend(handles=hs,loc='lower center',bbox_to_anchor=(.53,.005),frameon=False,ncol=4,
           columnspacing=1.9,fontsize=10,handlelength=1.75,handletextpad=.55)
save(fig,'parity')
