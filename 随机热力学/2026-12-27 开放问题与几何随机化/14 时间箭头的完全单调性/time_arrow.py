"""Entropy, discrimination and a hidden-state test. Python >=3.10, NumPy, SciPy, Matplotlib.
Every argument is dimensionless. Run with --plot to regenerate the manuscript figures.
All finite words are summed explicitly. No trajectories, accelerators or data files needed.
"""
import os
for key in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[key] = '1'
from pathlib import Path
import argparse, json, itertools
import numpy as np
from scipy.linalg import expm
from scipy.special import erfc, ive, expit
from scipy.optimize import brentq
from scipy.stats import poisson, skellam
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def ring(q,p):
    q=np.asarray(q,float)
    d=len(q)
    assert d>=3 and min(q)>0 and .5<p<1
    G=np.zeros((d,d))
    for i in range(d):
        G[i,(i+1)%d]=q[i]*p
        G[i,i-1]=q[i]*(1-p)
        G[i,i]=-q[i]
    pi=(1/q)/(1/q).sum()
    assert max(abs(pi@G))<2e-12
    return G,pi

def words(P,pi,obs,n):
    """Probability for every length n+1 word in lexicographic order."""
    obs=np.asarray(obs)
    R=np.eye(obs.max()+1)[obs].T
    f=pi*R
    for _ in range(n):
        f=((f@P)[:,None,:]*R[None,:,:]).reshape(-1,len(pi))
    z=f.sum(axis=-1).reshape((len(R),)*(n+1))
    assert abs(z.sum()-1)<3e-12
    return z

def overlap(z):
    return np.minimum(z,z.T).sum()

def finite_camera(q,p,dt,n):
    G,pi=ring(q,p)
    P=expm(G*dt)
    z=words(P,pi,[0,1,0,1],n)
    return overlap(z)

def fourier(q,p,T,N=256):
    """Full-path overlap from a Hermitian tilt. Phase wraps to the Poisson kernel.
    Integral evaluated by periodic trapezoid rule, doubled independently below.
    """
    G,pi=ring(q,p)
    q=np.asarray(q)
    a=np.log(p/(1-p))
    angles=np.arange(N)*(2*np.pi/N)
    z=np.exp(-a/2)
    weights=(1-z*z)/(1+z*z-2*z*np.cos(angles))/N
    v=np.sqrt(pi)
    h=np.zeros(len(T))
    for angle,w in zip(angles,weights):
        K=np.diag(q).astype(complex)
        for i in range(len(q)):
            j=(i+1)%len(q)
            K[i,j]=-np.sqrt(G[i,j]*G[j,i])*np.exp(1j*angle)
            K[j,i]=K[i,j].conjugate()
        ev,U=np.linalg.eigh(K)
        assert min(ev)>-1e-10
        h+=w*(abs(v@U)**2@np.exp(-np.outer(ev,T)))
    return h

def uniformization(q,p,t,tol=1e-14):
    """Independent Poisson clock, retaining signed entropy counts and null steps.
    Truncation error <= Poisson survival times one, apart from roundoff."""
    G,pi=ring(q,p)
    rate=max(q)
    n=int(poisson.isf(tol,rate*t))+1
    assert poisson.sf(n,rate*t)<tol
    weight=poisson.pmf(np.arange(n+1),rate*t)
    f=np.zeros((len(q),2*n+1)); f[:,n]=pi
    w=np.asarray(q)[:,None]/rate
    h=weight[0]
    for k in range(1,n+1):
        jump=w*f
        f=f-jump+p*np.roll(jump,(1,1),(0,1))+(1-p)*np.roll(jump,(-1,-1),(0,1))
        h+=weight[k]*(f[:,n].sum()+2*f[:,:n].sum())
    return h

def skellam_overlap(A,p):
    x=p*A; y=(1-p)*A
    return np.exp(2*np.sqrt(x*y)-A)*ive(0,2*np.sqrt(x*y))+2*skellam.cdf(-1,x,y)

def dft_overlap(d):
    def val(m):
        y=brentq(lambda x:x*np.tanh(x/2)-m,0,m+3)
        return 2*expit(-y)
    return np.array(list(map(val,d)))

def camera_gap(q,p,T,weak=.54):
    G,pi=ring(q,p)
    W,rho=ring([1.,1.,1.],weak)
    P=expm(G*T)
    R=expm(W*T)
    both=[]
    info={}
    for n in [2,4]:
        z=words(P,pi,[0,1,0,1],n)
        full=words(P,pi,[0,1,2,3],n)
        u=words(R,rho,[0,1,2],n)
        z6=np.kron(z,u)
        if n==4:
            signs=np.sign(z6-z6.T)
            assert abs((1-overlap(z6))-(z6*signs).sum())<1e-12
            idx=np.unravel_index((z-z.T).argmax(),z.shape)
            info.update(word=''.join(map(str,idx)),F=float(z[idx]),R=float(z.T[idx]))
        both.append([overlap(full),overlap(z),overlap(z6)])
    b,c=np.array(both)
    return np.array([b,c,c-b*b]),info

def finite_sample_certificate(z6,N=500000,seed=20261227,alpha=.01):
    """Illustrative calibration. Fresh independent 5-frame movies from the exact word law.
    The antisymmetric test function is set before drawing the movies."""
    z=np.sign(np.round(z6-z6.T,14))
    rng=np.random.default_rng(seed)
    empirical=rng.multinomial(N,z6.ravel()).reshape(z6.shape)/N
    y=empirical.sum(axis=(-2,-1))
    d=1-overlap(y)
    T=(empirical*z).sum()
    r=np.sqrt(2*np.log(2/alpha)/N)
    b=min(1,d+r)
    return dict(N=N,seed=seed,alpha=alpha,tv2_emp=d,signed4_emp=T,rad=r,
                reject_margin=T-r-(2*b-b*b))

def plot(d,fast,gauss,local,full,lags,scores):
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.2,'axes.linewidth':.68,
                          'xtick.major.size':3,'ytick.major.size':3,'pdf.fonttype':42})
    fig,(l,r)=plt.subplots(1,2,figsize=(7.04,2.70),layout='constrained')
    for ax in (l,r):
        ax.spines[['top','right']].set_visible(False)
        ax.grid(axis='y',color='#dee5e6',lw=.52,zorder=0)
        ax.set_axisbelow(True)
    for y,c,ls,txt in [(full,'#9a3929','-','Two exit rates'),(local,'#d38a27','--','Independent jumps'),
                       (gauss,'#006f71','-','Brownian optimum'),(fast,'#5e697e',':','Fluctuation theorem')]:
        l.plot(d,y,color=c,lw=1.8,ls=ls,label=txt)
    l.set(xlim=(0,11),ylim=(0,1),xlabel=r'Mean entropy $\sigma T$',ylabel=r'Overlap $B=2P_{\rm err}$')
    l.set_title('(a)  Complete paths',loc='left',fontsize=9.3,fontweight='semibold')
    l.legend(frameon=False,fontsize=7.2,loc='upper right',handlelength=2.1)
    r.axhline(0,color='#455669',lw=.85)
    for i,c,ls,txt in [(0,'#006f71','-','All four states'),(1,'#9a3929','-','Parity'),(2,'#5d4583','--','Six symbols')]:
        r.semilogx(lags,scores[:,2,i],color=c,ls=ls,lw=1.6,label=txt)
        r.scatter(1,scores[np.argmin(abs(lags-1)),2,i],s=14,color=c,zorder=4)
    r.set(xlim=(lags.min(),lags.max()),xlabel=r'Frame spacing $\Delta$',ylabel=r'$B_4-B_2^2$')
    r.set_title('(b)  Five-frame witness',loc='left',fontsize=9.3,fontweight='semibold')
    r.legend(frameon=False,fontsize=7.2,loc='upper left',handlelength=2.1)
    fig.savefig('arrow_profiles.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plot',action='store_true')
    args=parser.parse_args()
    q=np.array([1.1,1.1,.16,.16]);p=.995
    aff=np.log(p/(1-p))
    rate=4/np.sum(1/q)
    sigma=rate*(2*p-1)*aff
    d=np.linspace(1.e-6,11,241)
    t=d/sigma
    gauss=erfc(np.sqrt(d)/2)
    ft=dft_overlap(d)
    local=skellam_overlap(rate*t,p)
    full=fourier(q,p,t)
    assert min(gauss-ft)>-1e-12 and min(local-gauss)>-1e-12 and min(full-local)>-1e-12
    same=fourier(np.full_like(q,rate),p,t)
    err=np.max(abs(local-same))
    quad=np.max(abs(full-fourier(q,p,t,N=512)))
    emax=max(abs(uniformization(q,p,t[i])-full[i]) for i in range(0,len(d),8))
    assert max(err,emax,quad)<2e-11
    P,pi=ring(q,p)
    Q,pi3=ring([1,1,1],.52)
    z6=np.kron(words(expm(P),pi,[0,1,0,1],4),words(expm(Q),pi3,[0,1,2],4))
    st=finite_sample_certificate(z6)
    lags=np.logspace(-2,1.5,141)
    scores=np.array([camera_gap(q,p,dt,.52)[0] for dt in lags])
    mat,word=camera_gap(q,p,1,.52)
    assert scores[:,2,0].min()>-3e-12 and max(mat[2,1:])<-.026 and st['reject_margin']>0
    x=.22
    generated=fourier(q,p,x*np.arange(27))
    diffs=[float(min((-1)**n*np.diff(generated,n=n))) for n in range(10)]
    assert min(diffs)>-2e-12
    rho=1/(np.sum(1/q))
    data=dict(q=q.tolist(),p=p,activity=rate,sigma=sigma,affinity=aff,
              cubic_coefficient=abs(rho*(2*p-1)*(q[0]-q[2])*(q[1]-q[3]))/2,
              skellam_err=err,uniformization_err=emax,quadrature_delta=quad,
              overlap_columns=['visible_full','parity_only','parity_plus_ternary'],
              rows=['two_intervals','four_intervals','gap'],unit_spacing=mat.tolist(),
              parity_word=word,finite_sample=st,minimum_signed_differences=diffs,
              profiles={str(i):dict(entropy=d[i],fluctuation_only=ft[i],diffusion=gauss[i],
                                     independent=local[i],ring=full[i]) for i in [22,87,153,240]})
    Path('arrow_summary.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(data,indent=2))
    if args.plot:plot(d,ft,gauss,local,full,lags,scores)
if __name__=='__main__':main()
