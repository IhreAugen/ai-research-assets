"""Read-only checks of saved data. No imports from the generators."""
import csv
import functools
import math
from pathlib import Path
from fractions import Fraction as Q
import mpmath as mp
from scipy.integrate import solve_ivp

BASE=Path(__file__).resolve().parent
mp.mp.dps=65
checks=[]
neg=[]

def rows(stem,n):
    with (BASE/(stem+'.csv')).open(encoding='utf8') as f:
        data=list(csv.DictReader(f))
    assert len(data)==n
    return data

def num(strval):
    v=Q(strval)
    return mp.mpf(v.numerator)/v.denominator

def bound(row,name,v):
    lo=num(row[name+'_lo'])
    hi=num(row[name+'_hi'])
    return lo<=v<=hi and hi-lo<mp.mpf("2.01e-17")

def check(name,key,predicate,detail=''):
    if detail=='':
        detail={'Riccati':'8e-11','derivative crossover':'8e-11','radius':'1e-17','mass scaling':'1e-17',
                'integrated free':'1e-48','integrated fixed':'1e-48','integral chords':'rational',
                'intersection':'rational','joint':'rational','cyclic intervals':'rational'}.get(name,'saved bracket')
    if not predicate:
        raise AssertionError((name,key,detail))
    checks.append([name,key,detail,"passed"])

def reject(name,key,accepted):
    if accepted:
        raise AssertionError(("mutation passed",name,key))
    neg.append([name,key,"rejected"])

@functools.lru_cache(None)
def solve(s):
    # Use p=tan(t/2), solving p+(1+p^2)atan(p)=x. Independent parametrization.
    x=2*mp.pi*num(s)
    p=mp.findroot(lambda p:p+(1+p*p)*mp.atan(p)-x,
                  (mp.mpf(0),mp.sqrt(1+x)+1),solver="anderson",tol=mp.mpf("1e-59"))
    t=2*mp.atan(p)
    assert 0<t<mp.pi and abs(p+(1+p*p)*mp.atan(p)-x)<mp.mpf('1e-50')
    return t,2*t*(x-p)/x**2

def scalar_test():
    dat=rows('boundary',343)
    for j,r in enumerate(dat):
        t,F=solve(r["s"])
        x=2*mp.pi*num(r['s'])
        p=2*t*mp.tan(t/2)
        bits=[bound(r,'t',t),bound(r,'B',F),bound(r,'P0',p),
              bound(r,'dF_dx',(2*t-2*x*F)/x**2)]
        check('alternate root',r["s"],all(bits))
        if j in [1,90,160,202,340]:
            reject("wrong area factor",r['s'],bound(r,'B',solve(2*Q(r['s']))[1]))
            reject("swapped endpoints",r['s'],bound({**r,'B_lo':r['B_hi'],'B_hi':r['B_lo']},'B',F))
    for r in rows("cycles",465):
        key=' '.join(r[k] for k in ['genus','s','length','turns','increments'])
        m,n=int(r['length']),int(r['turns'])
        d=[Q(r['first'])]+[Q(r['rest'])]*(m-1)
        k,s=2*int(r['genus'])-2,Q(r['s'])
        value=sum(num(a)*solve(a*s*k)[1] for a in d)/n
        check('cycle',key,sum(d)==n and bound(r,'ratio',value) and
              bound(r,'jensen',solve(Q(n,m)*k*s)[1]) and bound(r,'best',solve(s)[1]))
    for r in rows("uniform",365):
        x=2*mp.pi*num(r['s'])
        t,F=solve(r['s'])
        v=2*(mp.log(x+mp.sqrt(1+x*x))/x-1/(1+mp.sqrt(1+x*x)))
        check('constrained',r['s'],v>F and bound(r,'free',F) and bound(r,'fixed',v)
              and bound(r,'relative_loss',v/F-1) and bound(r,'difference',v-F))
    for r in rows("profiles",483):
        x=2*mp.pi*num(r["s"])
        t,F=solve(r["s"])
        u=mp.mpf(r["i_over_160"])/160
        rho=(1+mp.cos(t*(2*u-1)))/(1+mp.cos(t))
        r0=1+2*x*x*u*(1-u)/(1+mp.sqrt(1+x*x))
        check('profile',r["s"]+' '+r["i_over_160"],bound(r,'density',rho)
              and bound(r,'current',rho*t/x) and bound(r,'fixed_density',r0))
    for s in ['1/8','1/2','1','2','10']:
        x=2*mp.pi*num(s)
        t,F=solve(s)
        for name,f,cur in [
            ('free',lambda u:mp.cos(t*(u-mp.mpf('.5')))/mp.cos(t/2),lambda u,f:t*f(u)**2),
            ('fixed',lambda u:mp.sqrt(1+2*(mp.sqrt(1+x*x)-1)*u*(1-u)),lambda u,f:x)]:
            I=mp.quad(lambda u:cur(u,f),[0,1])
            J=mp.quad(lambda u:mp.diff(f,u)**2+(cur(u,f)/f(u))**2,[0,.5,1])
            ref=F if name=='free' else 2*(x*mp.asinh(x)+1-mp.sqrt(1+x*x))/x**2
            check('integrated '+name,s,abs(I-x)+abs(J/x**2-ref)<mp.mpf('1e-48'))
            if name=='fixed':
                reject('freeze the current',s,abs(J/x**2-F)<mp.mpf('1e-12'))

def analytic_tests():
    # Integrate the Riccati equation backwards from the open end in log coordinates.
    # D=-V'/V. For e=z*D, d e/d log(z)=e+e^2+tau^2*z^2-k(k+1)(z/sin(z))^2.
    data=rows("slopes",768)
    for a in sorted({r['kappa'] for r in data}):
        k=float(Q(a))
        for b in ['0','1/2','99/100']:
            tau=(1+k)*float(Q(b))
            def ode(v,e):
                z=math.exp(v)
                return [e[0]+e[0]**2+(z*tau)**2-k*(k+1)*(z/math.sin(z))**2]
            sol=solve_ivp(ode,[math.log(math.pi/2),-24],[0.0],method='DOP853',
                  rtol=3e-13,atol=3e-14,max_step=.08,dense_output=True)
            assert sol.success
            for r in data:
                if r['kappa']!=a or r['tau_over_threshold']!=b:
                    continue
                z=2.**(-int(r['j']))
                H=float(r['D_lo'])*z
                err=abs(sol.sol(math.log(z))[0]-H)
                key=" ".join([a,b,r['j']])
                check('Riccati',key,err<8e-11)
                if b=='0' and int(r['j'])==3:
                    reject('omit cusp angular factor',key,abs(H-k)<1e-8)
            if b=='0':
                row=next(row for row in rows("turning",8) if row["kappa"]==a)
                zz=float(row['z_lo'])
                e=sol.sol(math.log(zz))[0]
                check('derivative crossover',a,abs(e-k)<8e-11)
    for r in rows("moments",48):
        # Integrate in physical radius rather than conformal coordinate.
        ell=mp.mpf(2)**(-int(r["j"]))
        w=ell/(2*mp.acos(4*ell))
        t,F=solve(r['s'])
        P0=2*t*mp.tan(t/2)
        R=mp.acosh(1/(4*ell))
        def test(v,n):
            u=w/ell*(2*mp.atan(mp.exp(-v))-mp.asin(4*ell))
            f=u if n==1 else mp.sin(t*u)*mp.sin(t*(1-u))/mp.cos(t/2)**2
            return ell*mp.cosh(v)*f
        j=int(r['j'])
        if j in [4,20,64,112]:
            I,J=[mp.quad(lambda v:test(v,n),[0,R/2,R]) for n in [1,2]]
            err=abs(I/num(r["first"])-1)+abs(J/num(r["extra_half_mass"])-1)
            check('radius',r['s']+' '+str(j),err<mp.mpf('1e-17'))
        check("mass scaling",r['s']+' '+str(j),
              abs(num(r['scaled_mass'])-num(r['extra_half_mass'])/(P0*w*mp.log(1/w)))<mp.mpf('1e-17'))

def discrete():
    for r in rows('periods',715):
        i,j,K=map(int,[r['source'],r['target'],r['K']])
        inc=Q(j-i,K)
        check('integral chords',f'{K} {i} {j}',Q(r['correction'])==inc and
              Q(r['naive_period'])==inc and r['complement']=='1' and r['corrected_period']=='0'
              and Q(r['energy_per_conductance'])==inc**2)
        if i==0 and j==K-1:
            reject("erase matching period",K,inc.denominator==1)
    for r in rows('rounding',255):
        d,y,b=map(Q,[r['delta'],r['minimum_y'],r['offset']])
        check('intersection',r['delta'],y*(d*d+(d-1)**2)==1 and
              b==d*d*y-d and Q(r['gap_below'])==Q(1,10**6)/y)
        if d in (Q(1,256),Q(1,8),Q(1,4)):
            reject("assume midpoint",r['delta'],y>=2)
    for line in rows("joint",40):
        d=[Q(s) for s in line["forward_gaps"].split()]
        n=int(line["punctures"])
        y=Q(line["joint_threshold"])
        r=[Q(s) for s in line["new_gaps"].split()]
        key=str(n)+" "+line["pattern"]
        # Recover all gap increments from simultaneous equality at the threshold.
        check("joint",key,len(d)==n and sum(d)==sum(r)==1 and all(a>0 for a in d)
              and all(y*a*a==b for a,b in zip(d,r,strict=True)))
        best=max(1/(a*a+(1-a)**2)
                 for i in range(n) for j in range(1,n) for a in [sum((d+d)[i:i+j])])
        check("cyclic intervals",key,best==Q(line['strongest_pair']) and
              y-best==Q(line['improvement']) and y*Q(line['sum_squares'])==1)
        if n>2 and line['pattern']=='equal':
            reject("replace joint by pairs",key,y==best)
    assert all(r["residual"]=='0' for r in rows('identities',32))
    for stem,heads,record in [('independent',['method','case','criterion','status'],checks),
                             ('rejections',['mutation','case','status'],neg)]:
        with (BASE/(stem+'.csv')).open('w',encoding='utf8',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(heads)
            writer.writerows(record)
        print(stem,len(record))
if __name__=='__main__':
    scalar_test()
    analytic_tests()
    discrete()
