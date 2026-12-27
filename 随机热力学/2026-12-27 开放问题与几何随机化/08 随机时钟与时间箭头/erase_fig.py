from erase import *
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

def main():
    fig,(a,b)=panels(('When reversal becomes feasible','Cost of erasing one oscillatory mode'),(7.2,2.83))
    h=np.linspace(hc+.0007,1.8,1000)
    t=np.pi/np.sqrt(4*np.sinh(h)**2-1)
    a.axvspan(0,hc,facecolor='#E4EBEF')
    a.fill_between(h,t,14,color=ice)
    a.plot(h,t,c=teal,lw=2.)
    a.axvline(hc,color=navy,ls=':',lw=.9)
    a.text(.22,6,'Real\nmodes',ha='center',va='center',fontsize=8.7,color=navy)
    a.text(1.26,6.1,'Reversible movie\npossible',ha='center',va='center',fontsize=8.8,color=teal)
    a.text(.85,.56,'Time arrow survives',ha='center',va='center',fontsize=8.4,color=navy)
    a.set(xlabel='drive per edge $h$',ylabel='largest allowed lag',xlim=(0,1.8),ylim=(.35,14),yscale='log')
    a.set_xticks([0,hc,1.,1.5],['0',r'$h_c$','1','1.5'])
    a.set_yticks([.4,1.,2.,4.,8.],['.4','1','2','4','8'])
    a.minorticks_off()
    a.annotate(r'$T_*=\pi/\omega$',xy=(.95,1.6),xytext=(1.26,2.5),arrowprops=dict(arrowstyle='-',color=navy,lw=.8))
    x=np.linspace(0,3.,300)
    b.plot(x,1/(1+np.exp(-np.pi*x)),color=teal,label='exact minimum',lw=2)
    vals=np.array(speed_bound()['lp_conditional_means'])
    b.scatter(vals[:,0],vals[:,2]/pi,marker='o',edgecolor=orange,facecolor='white',lw=1.3,s=26,label='time-grid LP',zorder=3)
    b.set(xlabel=r'damping / frequency $a/\omega$',ylabel=r'minimum mean delay $\omega\,\langle Y\rangle/\pi$',xlim=(-.08,3.1),ylim=(.465,1.045))
    b.legend(loc='lower right',fontsize=8.8)
    save(fig,'clock_erasure')
    fig,(a,b)=panels(('The two delays are each irreversible','Signal close to the first zero'),(7.15,2.83))
    h=1.
    Q=triangle(h)
    p=stationary(Q)
    alpha,d=rates(h)
    T=np.pi/np.sqrt(d)
    delta=.15*T
    qstar=1/(1+np.exp(2*alpha*delta))
    V,U=expm((T-delta)*Q),expm((T+delta)*Q)
    q=np.linspace(0,.17,500)
    hidden=np.array([kl(p,z*V+(1-z)*U) for z in q])
    tagged=q*kl(p,V)+(1-q)*kl(p,U)
    a.plot(q,tagged*1.e9,color=navy,label='label kept')
    a.plot(q,hidden*1.e9,color=teal,label='label erased',lw=2.)
    a.axvline(qstar,ls=':',color=grey,lw=.9)
    a.plot(qstar,0,'o',color=orange,mfc='white',mew=1.4,ms=5)
    a.set(xlabel=r'probability of the shorter lag',ylabel=r'nats per record $(10^{-9})$',xlim=(0,.17),ylim=(-1.7,41))
    a.legend(loc='upper left',fontsize=8.)
    a.annotate(r'$p_*$',xy=(qstar,.5),xytext=(.077,6.),arrowprops=dict(arrowstyle='-',color=navy,lw=.75))
    ts=np.logspace(-5,-1.4,50)
    coef=triangle_checks()['quadratic_coefficient']
    b.loglog(ts,ts**2*coef,color=navy,ls='--',label='quadratic limit')
    for s,col in [(-1,teal),(1,orange)]:
        ys=[kl(p,expm((T+s*t)*Q)) for t in ts]
        b.loglog(ts,ys,marker='s' if s==1 else 'o',ms=3.4,mfc='white',markevery=4,color=col,lw=.7,
                 label=r'$T_*+|\delta|$' if s==1 else r'$T_*-|\delta|$')
    b.legend(loc='lower right',fontsize=8.1)
    b.set(xlabel=r'timing offset $|\delta|$',ylabel=r'nats per record')
    save(fig,'clock_blind')
if __name__=='__main__':main()
