"""Independent numerical spectral lower tests. All tests are finite fields,
never claims of a global numerical optimum. Compare the derivative at the
nonzero root with the reversed duration predicted from hits.
"""
from itertools import combinations
import numpy as np
from scipy.linalg import eig
from scipy.optimize import minimize_scalar
from order import Q,Ball,order,hits,edges,msum,emit,record,diag,sym,Mat,plus
from witness import model
from markers import sample

def run(F,U,pi,n,case):
    G,P,T,V,R,S=order(F,U)
    p=np.array(pi,float)
    F0=np.array(F.tolist(),float)
    U0=np.array(U.tolist(),float)
    rate=(F0+U0)/p[:,None]
    d=rate.sum(1)
    current=(U0-U0.T)
    mask=(U0>0)
    root=np.zeros_like(rate)
    h=np.ones(n)
    if case>=24 and case<30:
        i,j=0,2
        h[j]=float(T[j,i]/T[i,j])
    root[mask]=np.log((U0*h[None,:])[mask]/(U0.T*h[:,None])[mask])
    def tilted(b,matrix=False):
        L=rate*np.exp(-b)-np.diag(d)
        w,l,r=eig(L,left=True,right=True)
        k=np.argmax(w.real)
        u=l[:,k].real
        v=r[:,k].real
        assert abs(w[k].imag)<1e-7 and min(u/u[0])>0 and min(v/v[0])>0
        grad=-(u[:,None]*v[None,:]*L)/(u@v)
        f=-w[k].real+.5*np.sum(b*current)
        return (f,-w[k].real,grad-grad.T) if matrix else f
    def line(B):
        res=minimize_scalar(lambda s:-tilted(s*B),method='bounded',
                            bounds=(0.,max(3.,n+1)),options={'xatol':2e-10})
        assert res.success
        return -res.fun
    lb=max(0.,line(root))
    inc=list(hits(G,P))
    cap=float(S+sum(c for _,_,c in inc))
    V0=float(V)
    S0=float(S)
    assert V0-2.e-6<=lb<=cap+2.e-6
    speed=err=''
    if 24<=case<30:
        pred=1/float(sum(x[1]/x[0]*y for x,y in zip(inc,pi)))
        f,rootval,grad=tilted(root,True)
        assert abs(rootval)<1.e-7 and abs(f-S0)<1.e-7
        er=np.max(np.abs((grad-pred*current)[mask]))
        assert er<5.e-7
        assert lb>S0+1.e-6
        speed=format(pred,'.9f')
        err=format(float(er),'.12f')
    return dict(n=n,case=case,V=format(V0,'.8f'),S=format(S0,'.8f'),
                line=format(lb,'.8f'),hit_cap=format(cap,'.8f'),
                root_slope_ratio=speed,abs_residual=err)
def main():
    data=[]
    for n in range(3,9):
        for case in range(24):
            F,U,p=sample(n,case)
            data.append(run(F,U,p,n,case))
    for L in (1,2,3,4):
        n=3+L
        F,U,h,r=model(3,L,False,2,1)
        for q in (1,2,4):
            weights=[1]*3+[q]*L
            data.append(run(F,U,[Q(w,sum(weights)) for w in weights],n,24+q))
    emit('spectra',data)
    numeric=[r for r in data if r['root_slope_ratio']]
    stats={'networks':len(data),'root_checks':len(numeric),
           'largest_error_rounded':max(r['abs_residual'] for r in numeric)}
    record('spectra_check',stats)
    print('spectra',stats)
if __name__=='__main__':
    main()
