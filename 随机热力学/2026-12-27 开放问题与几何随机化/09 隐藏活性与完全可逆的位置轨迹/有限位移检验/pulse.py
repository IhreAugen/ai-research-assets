"""One-dimensional pulse measurement, CPU only. Run with Python 3, scipy, numpy and matplotlib.
The sign and interval in the accompanying note are analytic. The PDE solves below
only illustrate the effect and check the matching with two different generators.
"""
import os
for name in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[name] = '1'
from pathlib import Path
import csv
import math
from fractions import Fraction as Q
import numpy as np
from scipy.integrate import simpson, quad
from scipy.special import expit, kv
from scipy.sparse import diags, bmat, eye
from scipy.sparse.linalg import splu

OUT=Path(__file__).resolve().parent
Z=0.25
H=0.25
R=0.25
U=0.25

def exact_checks():
    # Exponential/cosh power sums with geometric upper bounds for the tails.
    def upper(x,k):
        p=sum((x**j/math.factorial(j) for j in range(k)),Q(0))
        return p+x**k/math.factorial(k)/(1-x/(k+1))
    x=Q(1,2)
    c=sum((x**(2*j)/math.factorial(2*j) for j in range(8)),Q(0))
    c+=x**16/math.factorial(16)/(1-x*x/(17*18))
    m=Q(1,2)+(c-Q(1,2))*(upper(x,16)-1)/x
    w=(1/(1+m)-m/4)/4
    assert w>0 and 1+w+w*w/2>Q(1026,1000)
    assert (1+Q(1,16)+Q(1,512))*Q(940,1000)>1
    # At matched switching, verify both generator identities using polynomials
    # in q=exp(y), for all y and z.
    import sympy as sp
    q,z=sp.symbols('q z', positive=True)
    p=q/(q+1)
    drift=-z*(q-1/q)/2
    g=drift+2*p-1
    dy=lambda a: q*sp.diff(a,q)
    for sign,weight in ((1,p),(-1,1-p)):
        assert sp.simplify(2*dy(weight)+g*weight-(drift+sign)*weight)==0
        assert sp.simplify(dy(dy(weight))+g*dy(weight)-z*(1-2*weight)/2)==0
    print('Exact checks passed. R_A < 0.940, R_E > 1.026 for the stated protocol.')

def bounds(u):
    m=.5+(np.cosh(R+H)-.5)*np.expm1(2*u)/(2*u)
    return np.exp(-Z*u),np.exp(u*(1/(1+m)-Z*m))

def generator(dy,drift):
    up=dy**-2+drift/(2*dy)
    down=dy**-2-drift/(2*dy)
    assert np.min(up)>0 and np.min(down)>0
    up[-1]=down[0]=0.
    return diags([down[1:],-up-down,up[:-1]],[-1,0,1],format='csc')

def run(k,edge=5):
    # Crank-Nicolson, no projection of the active process onto a passive model.
    y=np.arange(-edge*k,edge*k+1,dtype=float)/k
    dy=1/k
    dt=dy/4
    p=expit(y)
    f=-Z*np.sinh(y)
    N=len(y)
    switching=(Z/2)*eye(N,format='csc')
    LA=bmat([[generator(dy,f+1)-switching, switching],
             [switching,generator(dy,f-1)-switching]],format='csc')
    LE=generator(dy,f+np.tanh(y/2))
    def evolve_matrix(L):
        I=eye(L.shape[0],format='csc')
        inv=splu(I-dt*L/2)
        rhs=I+dt*L/2
        return lambda v: inv.solve(rhs@v)
    a,e=evolve_matrix(LA),evolve_matrix(LE)
    va=np.tile(y,2)
    ve=y.copy()
    j=np.flatnonzero(abs(y)<=R)
    l=j+round(H*k)
    den=np.exp(-Z*(np.cosh(y[j])-1))*np.cosh(y[j]/2)**2
    norm=simpson(den,x=y[j])
    avg=lambda v: simpson(den*v,x=y[j])/norm
    out=[]
    for m in range(1,round(2/dt)+1):
        va,ve=a(va),e(ve)
        if m%(k//8): continue
        t=m*dt
        # The active label is drawn at y, not y+h, in the shifted trial.
        plus,minus=np.split(va,2)
        a0=p[j]*plus[j]+(1-p[j])*minus[j]
        a1=p[j]*plus[l]+(1-p[j])*minus[l]
        ra=avg(a1-a0)/H
        re=avg(ve[l]-ve[j])/H
        correction=avg((p[l]-p[j])*(plus[l]-minus[l]))/H
        err=np.max(abs((p*plus+(1-p)*minus-ve)[abs(y)<=R+H]))
        out.append((edge,k,t,ra,re,correction,abs(re-ra-correction),err))
    return np.array(out)

def figure(rows):
    import matplotlib as mpl
    mpl.use('Agg')
    import matplotlib.pyplot as plt
    mpl.rcParams.update({'font.size':9,'axes.spines.top':False,'axes.spines.right':False,
                         'font.family':'DejaVu Sans','pdf.fonttype':42,'axes.labelcolor':'#213344',
                         'axes.edgecolor':'#8094A4','xtick.color':'#3B5368','ytick.color':'#3B5368'})
    A,E='#B34024','#006E78'
    fig,(ax,bx)=plt.subplots(1,2,figsize=(8.35,3.05),gridspec_kw={'wspace':.34})
    fig.subplots_adjust(left=.097,right=.978,bottom=.19,top=.82)
    y=np.linspace(-2.75,2.75,460)
    v=Z*(np.cosh(y)-1)
    w=v-2*np.log(np.cosh(y/2))
    ax.axvspan(-R,R,color='#EEF1F4',zorder=-2)
    ax.plot(y,v,color=A,label='Active trap')
    ax.plot(y,w,color=E,label='Equilibrium trap')
    ax.set(xlim=(-2.75,2.75),ylim=(-.27,1.4),xlabel='Position  y',ylabel='Potential in thermal units',xticks=[-2,-1,0,1,2])
    ax.set_title('(a)  Same unperturbed position law',loc='left',fontsize=10,weight='bold',pad=10)
    ax.legend(loc='upper center',frameon=False,fontsize=8)
    bx.axhline(1,c='#8997A1',ls=':',lw=1)
    bx.axvline(U,c='#8997A1',ls=':',lw=1)
    for j,c in [(3,A),(4,E)]:
        t=np.r_[0,rows[:,2]]
        yy=np.r_[1,rows[:,j]]
        bx.plot(t,yy,color=c,lw=2)
        value=rows[rows[:,2]==U,j][0]
        bx.scatter([U],[value],s=26,color=c,zorder=4)
        bx.annotate(f'{value:.3f}',(U,value),xytext=(7,7 if j==4 else -26),
                    textcoords='offset points',color=c,fontsize=9,weight='bold')
    bx.set(xlim=(0,1),ylim=(.62,1.13),xticks=[0,.25,.5,.75,1.],xlabel='Elapsed time  u',ylabel='Mean response per unit shift')
    bx.set_title('(b)  Amplification or attenuation',loc='left',fontsize=10,weight='bold',pad=10)
    fig.savefig(OUT/'pulse.pdf',metadata={'CreationDate':None})
    fig.savefig(OUT/'pulse.png',dpi=215)
    plt.close(fig)

def main():
    exact_checks()
    print('analytic bounds',bounds(U))
    mass=quad(lambda y: math.exp(-Z*(math.cosh(y)-1))*math.cosh(y/2)**2,-R,R)[0]
    print('bin probability',mass/(math.exp(Z)*(kv(0,Z)+kv(1,Z))))
    print('entropy rate',kv(0,Z)/(kv(0,Z)+kv(1,Z)))
    datasets=[run(k) for k in (32,64,128,256)]+[run(128,6)]
    for rows in datasets:
        print('half-width, resolution, time, active, equilibrium, gap formula, residual, baseline error')
        print(rows[rows[:,2]==U][0])
    assert np.allclose(datasets[2][:,3:5],datasets[3][:,3:5],atol=3e-5,rtol=0)
    assert np.allclose(datasets[2][:,3:5],datasets[-1][:,3:5],atol=3e-6,rtol=0)
    with (OUT/'pulse.csv').open('w',encoding='utf8',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['half_width','points_per_unit','u','active','equilibrium','gap_formula',
                         'gap_residual','baseline_error'])
        for row in np.vstack(datasets):
            writer.writerow([f'{x:.13g}' for x in row])
    figure(datasets[3])

if __name__=='__main__':
    main()
