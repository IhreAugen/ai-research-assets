"""Time reversal and optimal current clocks.  Python >= 3.10, NumPy >= 1.22.
Use --plot for the two manuscript figures (also requires Matplotlib).
All computations are deterministic, in double precision and on CPU.
"""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"
from pathlib import Path
import argparse, csv, json
import numpy as np

OUT = Path(__file__).resolve().parent
C0 = 2*np.sqrt(3)-3
X0 = 10+6*np.sqrt(3)
SEED = 817903


def lower(x):
    return np.where(x < X0, 2*C0*x/(2+x), 1-1/np.sqrt(1+2*x))


def model(pi, edges, h=.5):
    """Edges (i,j,n,J): half-affinity n*h, signed forward excess J>0.
    For n=0 the last parameter gives the common flow in EACH direction.
    Labels are retained, so parallel channels may be used.
    """
    pi = np.array(pi, float)
    d = len(pi)
    assert min(pi)>0 and abs(pi.sum()-1)<1.e-12
    i,j,n,f = np.array(edges,dtype=float).T
    i,j = i.astype(int),j.astype(int)
    assert np.all(i!=j) and min(n)>=0 and min(f)>0 and h>0
    assert np.all(n==np.floor(n))
    lo = f.copy()
    mask = n>0
    lo[mask] /= np.expm1(2*n[mask]*h)
    hi = lo+mask*f
    Ip,Ij = np.eye(d)[i],np.eye(d)[j]
    F = Ip.T*hi-Ij.T*lo
    R = Ip.T*lo-Ij.T*hi
    L = -F@(Ip-Ij)
    assert abs(L.sum(axis=0)).max()<1.e-11
    return pi,L,F,R,hi,lo,i,j,n,h


def compare(t,lam=.7,N=512):
    """All times use the forward steady state. Variance has no factor 1/2."""
    pi,L,F,R,hi,lo,i,j,n,h=t
    var = hi+lo
    net = hi-lo
    s = 2*n*h
    sig = net@s
    assert sig>0 and lam>0
    M = np.diag(pi)
    J = np.outer(pi,pi)
    C = (F/var)@F.T
    P = pi@np.linalg.solve(C,pi)
    field = np.linalg.solve(C+lam*(M-J)/2,pi)
    Pl = pi@field
    f = np.linalg.solve(J-L,F@s-pi*sig)
    Ps = var@((s+f[j]-f[i])**2)/sig**2
    # Independent check: exponential-time covariance from two current insertions.
    K = R.T@np.linalg.solve(lam*M-L,F-np.outer(pi,net))
    Q = np.diag(var)-K-K.T
    Pl2 = 1/(net@np.linalg.solve(Q,net))
    assert abs(Pl-Pl2)<2.e-9*Pl
    # Reconstruct the actual optimal increments and test both KKT equations.
    dstar = (field[i]+field[j])*net/(2*var)
    chi = -(field-pi@field)/2
    corrected = dstar+chi[j]-chi[i]
    assert min(field)>0
    assert abs(net@dstar-1)<5.e-10
    kkt = np.linalg.norm(Q@dstar-Pl*net)/np.linalg.norm(Pl*net)
    assert kkt<5.e-9
    assert abs(F@corrected-pi*(1+lam*chi)).max()<1.e-9
    assert abs(corrected@(corrected*var)+2*lam*(pi@(chi**2))-Pl)<5.e-9*Pl
    # Fold the Cauchy average onto the phase circle.
    theta=np.arange(N)*(2*np.pi/N)
    z=np.exp(-h)
    w=(1-z*z)/(1+z*z-2*z*np.cos(theta))
    A=np.zeros((N,len(pi),len(pi)),complex)
    for a,b,k,u,v in zip(i,j,n,hi,lo):
        A[:,a,a]+=u
        A[:,b,b]+=v
        Z=-np.sqrt(u*v)*np.exp(1j*k*theta)
        A[:,a,b]+=Z
        A[:,b,a]+=Z.conj()
    def resolvent(H):
        t=(np.linalg.solve(H,np.broadcast_to(pi,(N,len(pi)))[...,None])[...,0]@pi)
        assert abs(t.imag).max()<1.e-8*abs(t.real).max()
        return t.real
    tau_y = resolvent(A)
    reg_y = resolvent(A+lam*M)
    cen_y = resolvent(A+lam*(M-J))
    assert np.allclose(reg_y,cen_y/(1+lam*cen_y),rtol=3.e-10,atol=1.e-13)
    tau,b,hatP = [np.mean(v*w) for v in (tau_y,lam*reg_y,cen_y)]
    terr = abs(tau-np.mean(tau_y[::2]*w[::2]))
    berr = abs(b-np.mean(lam*reg_y[::2]*w[::2]))
    x=lam*Pl
    assert P<=Ps+2.e-9*Ps
    assert 2/sig+C0*(P-2/sig)-1.e-9*P<=tau<=P+1.e-9*P
    assert hatP<=Pl+1.e-9*Pl
    assert lower(x)-1.e-9<=b<=x/(1+x)+1.e-9
    # Strip bound in exact arithmetic. The final number is evaluated in float64.
    U=-np.diag(np.diag(L))
    for a,c,k,l,r in zip(i,j,n,hi,lo):
        U[a,c]-=np.sqrt(l*r)*np.cosh(k*h/2)
        U[c,a]=U[a,c]
    gap=np.linalg.eigvalsh(U)[0]
    assert gap>0
    err=2*(pi@pi)/gap*(1-z*z)/(1-np.sqrt(z))**2/np.expm1(N*h/2)
    return dict(sigma=sig,tau=tau,P=P,Ps=Ps,lam=lam,Pl=Pl,x=x,b=b,
                kkt=kkt,dPl=abs(Pl-Pl2)/Pl,dtau=terr/tau,db=berr,quad_tau=err,
                quad_b=err*lam,hatP=hatP)


def fork(delta,F=.1):
    """Split the middle site in proportions 1:2. Shift its stationary mass."""
    return model([.1,.1+delta,.2-delta,.6],
                 [(0,1,1,.2),(0,2,1,.4),(1,3,2,.2),
                  (2,3,2,.4),(3,0,3,.6),(1,2,0,F)])


def fork_ref():
    a=1/3
    J=.6
    f=J/np.expm1(1)
    g=J/(-np.expm1(-2))
    A=.1+a*(1-a)*(f+g)
    C=.05+a*(1-a)*(f*f/(2*f+J)+g*g/(2*g-J))
    return A,C


def random_model(rng,n):
    """Stationary fluxes by superposing cycles and reversible channels."""
    data=[]
    for r in range(rng.integers(1,4)):
        cycle=rng.permutation(n)
        flux=10**rng.uniform(-1,0)
        for i,j in zip(cycle,np.roll(cycle,-1)):
            data.append((int(i),int(j),int(rng.integers(1,5)),flux))
    for _ in range(rng.integers(0,n)):
        i,j=rng.choice(n,2,replace=False)
        data.append((i,j,0,10**rng.uniform(-2,.2)))
    return model(rng.dirichlet(2*np.ones(n)),data,h=rng.uniform(.24,.86))


def figures(samples):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import FancyArrowPatch
    plt.rcParams.update({'font.size':8.3,'font.family':'DejaVu Sans',
        'axes.spines.right':False,'axes.spines.top':False,'axes.linewidth':.65,
        'pdf.fonttype':42,'xtick.major.size':3,'ytick.major.size':3,
        'mathtext.fontset':'stixsans','axes.labelpad':2.5})
    navy,red,teal,ink='#193957','#bb441a','#00756e','#172b3b'

    def save(fig,name):
        for ext in ['.pdf','.png']:
            fig.savefig(OUT/(name+ext),dpi=210,pad_inches=.025,bbox_inches='tight',
                        metadata={'Creator':'Matplotlib'})
        plt.close(fig)

    fig,(a,b)=plt.subplots(1,2,figsize=(7.0,2.03),
                            gridspec_kw={'width_ratios':[.87,1.14]})
    fig.subplots_adjust(wspace=.36)
    nodes=np.array([[0.,.24],[1.,.96],[1.,.24],[2.,.24]])
    a.set(xlim=(-.42,2.46),ylim=(-.62,1.42))
    a.axis('off')
    for i,j,k,rad in [(0,1,1,0),(1,3,1,0),(0,2,2,0),(2,3,2,0),(3,0,3,-.48)]:
        a.add_patch(FancyArrowPatch(nodes[i],nodes[j],shrinkA=10,shrinkB=10,
            lw=.65+.67*k,arrowstyle='-|>',mutation_scale=9,color=navy,
            connectionstyle='arc3,rad='+str(rad)))
    a.plot([1,1],[.24,.96],':',lw=1.65,color=teal)
    for i,(x,y) in enumerate(nodes):
        c=teal if i in (1,2) else navy
        a.scatter(x,y,s=260,color=c,zorder=5)
        a.text(x,y,['0','a','b','2'][i],va='center',ha='center',
               color='white',zorder=6,weight='bold',fontsize=8.5)
    for xy,s in [((-.07,-.066),'0.10'),((1.,1.19),r'$0.10+\delta$'),
                  ((1.,-.02),r'$0.20-\delta$'),((2.07,-.066),'0.60')]:
        a.text(*xy,s,ha='center',color=ink,fontsize=8.7)
    a.text(.24,.77,'1',color=navy)
    a.text(.47,.35,'2',color=navy)
    a.text(1,-.51,'3',color=navy,ha='center')
    a.text(.02,.94,'(a)',transform=a.transAxes,weight='bold')
    A,C=fork_ref()
    xx=np.linspace(-.10,.20,350)
    for c,col,st in [(1/A,teal,'-'),(1/C,navy,'--'),(2/A,red,'-.')]:
        b.plot(xx,c*xx**2,color=col,lw=1.8,ls=st)
    b.set(xlim=(-.10,.235),ylim=(-.004,.26),xticks=[-.1,0.,.1,.2],
          yticks=[0,.1,.2],xlabel=r'Stationary mass shift $\delta$',
          ylabel='Excess time')
    for k,y,col,s in [(1,.112,teal,r'$\tau$'),(2,.182,navy,r'$P$'),
                      (3,.229,red,r'$P_S$')]:
        b.text(.203,y,s,color=col,fontsize=10)
    b.axvline(0,color='#9ba8b6',lw=.7,zorder=-2,ls=':')
    b.text(.015,.91,'(b)',transform=b.transAxes,weight='bold')
    b.grid(axis='y',lw=.48,color='#d8e3e9')
    save(fig,'split_site')
    fig,a=plt.subplots(figsize=(3.46,2.55))
    x=np.geomspace(.005,320,550)
    hi=x/(1+x)
    lo=lower(x)
    a.fill_between(x,lo,hi,color='#dcefe9')
    a.scatter([r['x'] for r in samples],[r['b'] for r in samples],
              s=4,c=navy,alpha=.44,lw=0,zorder=2)
    a.set_xscale('log')
    a.plot(x,hi,color=navy,lw=1.55,label='One-way limit')
    a.plot(x,lo,color=teal,lw=1.8,label='Sharp lower bound')
    a.plot(x,1-(1+2*x)**(-.5),ls='--',color=red,lw=1.15,
           label='Uniform diffusion')
    a.plot(X0,lower(X0),'o',ms=4,color=red)
    a.annotate(r'$x_*$',(X0,lower(X0)),xytext=(42,.64),fontsize=9,
               arrowprops={'arrowstyle':'->','lw':.75,'color':ink})
    a.set(xlim=(.008,280),ylim=(0,1.025),
          xlabel=r'Clock noise  $x=\lambda P_\lambda$',
          ylabel=r'Mean overlap  $b_\lambda$',
          xticks=[.01,.1,1,10,100],yticks=[0,.25,.5,.75,1.])
    a.legend(loc='upper left',frameon=False,fontsize=6.75,
             borderpad=.1,handlelength=1.6)
    a.grid(axis='y',color='#c7d3d8',lw=.44,zorder=-3)
    a.set_axisbelow(True)
    save(fig,'noise_band')


def main(plot=False):
    A,C=fork_ref()
    assert A>C>A/2
    tri=[(0,1,1,.2),(1,2,2,.2),(2,0,3,.2)]
    examples={
        'triangle':compare(model([.1,.3,.6],tri)),
        'pendant':compare(model([.1,.2,.3,.4],tri+[(0,3,0,.4)])),
        'matched':compare(fork(0.)),
        'mismatched':compare(fork(.15))}
    e=examples['triangle']
    assert abs(e['P']-e['tau'])<1.e-12
    e=examples['pendant']
    assert abs(e['P']-e['Ps'])<1.e-12 and abs(e['P']-e['tau']-.4)<1.e-12
    base=examples['matched']['P']
    err=0.
    for delta in np.linspace(-.099,.199,101):
        g=compare(fork(delta))
        for key,a in [('P',C),('Ps',A/2),('tau',A)]:
            err=max(err,abs(g[key]-base-delta**2/a))
    assert err<5.e-12
    rng=np.random.default_rng(SEED)
    samples=[]
    for _ in range(384):
        n=int(rng.integers(3,9))
        t=random_model(rng,n)
        samples.append(dict(states=n,channels=len(t[5]),
            **compare(t,lam=10.**rng.uniform(-2.5,2.2),N=512)))
    with (OUT/'networks.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(samples[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(samples)
    result=dict(seed=SEED,split_A=A,split_C=C,split_error=err,examples=examples,
        maxima={k:max(v[k] for v in samples)
                for k in ['dtau','db','dPl','kkt','quad_tau','quad_b']})
    (OUT/'clocks.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(result['maxima'], 'split',A,C,err)
    for label,val in examples.items():
        print(label, *(format(val[k],'.9g') for k in ('tau','P','Ps','Pl','b')))
    if plot:
        figures(samples)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--plot',action='store_true')
    main(parser.parse_args().plot)
