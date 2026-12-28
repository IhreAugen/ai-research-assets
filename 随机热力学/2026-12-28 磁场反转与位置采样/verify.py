"""Independent Gaussian calculations for two-scale position sampling (row observations)."""
from pathlib import Path
import csv
import json
import math
import platform
import numpy as np
import scipy
from scipy.linalg import expm, solve_continuous_lyapunov, eigvalsh, block_diag
from scipy.integrate import quad_vec, quad
from scipy.optimize import least_squares

I = np.eye(2)
O = np.zeros_like(I)
J = np.array([[0., -1.], [1., 0.]])
KAPPA, T, OMEGA = 3., 1.3, .8


def write_csv(name, rows):
    with Path(name).open('w', newline='', encoding='ascii') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


def complexpart(B):
    return (B[0, 0]+B[1, 1]+1j*(B[1, 0]-B[0, 1]))/2


def H(lam, b):
    g = 1-1j*b
    return 1/g+np.expm1(-lam*g)/(lam*g*g)


def stationary(m, k, b, omega, temp):
    s = temp/(k+b*omega-m*omega**2)
    assert s > 0
    return np.block([[s*I, -omega*s*J], [omega*s*J, (temp/m+omega**2*s)*I]])


def exact(m, lam, k, b, omega, temp, independent=False):
    h = m*lam
    A = np.block([[O, I], [(-k*I+omega*J)/m, (-I+b*J)/m]])
    B = np.vstack([O, I/m])
    S = stationary(m, k, b, omega, temp)
    # Propagate with a constant force. Last two columns are the step response.
    aug = np.block([[A, B], [np.zeros((2, 6))]])
    propagator = expm(h*aug)
    E = propagator[:4, :4]
    chi = propagator[:2, 4:]
    C = [(np.linalg.matrix_power(E, i) @ S)[:2, :2] for i in range(5)]
    s = C[0][0, 0]
    raw = complexpart(C[1]).imag/h
    full = (C[1]-C[0]+temp*chi)/h
    corrected = complexpart(full).imag
    rate = 2*omega**2*s/temp
    bound = np.sum(full**2)/(s*temp)
    assert bound <= rate+1e-10
    result = dict(m=m, lam=lam, b=b, omega=omega, k=k, temp=temp,
                  s=s, raw=raw, response=complexpart(chi).imag/h,
                  corrected=corrected, target=omega*s, limit_raw=omega*s-temp*H(lam,b).imag,
                  rate=rate, bound=bound)
    if independent:
        # Independently reconstruct covariance by Lyapunov, and average lag by quadrature.
        lyap = solve_continuous_lyapunov(A, -2*temp*B@B.T)
        avg, err = quad_vec(lambda r: (expm(h*r*A)@S)[:2, :2], 0., 1.,
                            epsabs=5e-14, epsrel=5e-14)
        result.update(lyapunov_rel=float(np.linalg.norm(lyap-S)/np.linalg.norm(S)),
                      identity_error=float(np.linalg.norm(full-omega*avg@J)),
                      avg_error_estimate=err, recovered=corrected/complexpart(avg).real)
        assert result['lyapunov_rel'] < 2e-8 and result['identity_error'] < 5e-9
        assert abs(result['recovered']-omega) < 1e-8
    return C, result


def passive(C, h):
    z2, z3 = [complexpart(2*C[q]-C[q-1]-C[q+1])/h for q in (2, 3)]
    R = z3/z2
    a = np.sqrt(R*(1-R)**2/z2)
    est_lam = -np.log(abs(R))
    return dict(z2r=z2.real, z2i=z2.imag, z3r=z3.real, z3i=z3.imag,
                lambda_est=est_lam, field_est=-a.imag/a.real, temp_est=est_lam/a.real**2,
                wrapped_est=np.angle(R)/est_lam)


def covariance(C, ell):
    return np.block([[C[i-j] if i >= j else C[j-i].T for j in range(5)]
                     for i in range(5)])+ell**2*np.eye(10)


def forward(h, parameters):
    """Scaled six-moment map, evaluated by a two-state complex propagator."""
    lam, b, temp, k, omega = parameters
    m = h/lam
    obs = []
    for field in (b, -b):
        s = temp/(k+field*omega-m*omega**2)
        # p=(C-s)/m, u=C'/m, with derivative in the fast variable.
        force = -k+1j*omega
        A = np.array([[0., 1., 0.], [m*force, -1+1j*field, force*s],
                      [0., 0., 0.]])
        E = expm(A*lam)
        x = np.array([0., 1j*omega*s, 1.])
        c = []
        for _ in range(4):
            x = E@x
            c.append(x[0])
        if not obs:
            for q in (1, 2):
                val = (2*c[q]-c[q-1]-c[q+1])/lam
                obs += [val.real, val.imag]
        obs.append(s+m*c[0].real)
    return np.array(obs)


def refine(m, b, omega, lam):
    h = m*lam
    theta = np.array([lam, b, T, KAPPA+m*omega**2, omega])
    C, _ = exact(m, lam, theta[3], b, omega, T)
    Cr, _ = exact(m, lam, theta[3], -b, omega, T)
    y = passive(C, h)
    observed = np.array([y['z2r'], y['z2i'], y['z3r'], y['z3i'], C[1][0, 0], Cr[1][0, 0]])
    t0, b0, l0 = y['temp_est'], y['field_est'], y['lambda_est']
    w0 = t0*(1/observed[4]-1/observed[5])/(2*b0)
    k0 = t0*(1/observed[4]+1/observed[5])/2+h/l0*w0**2
    start = np.array([l0, b0, t0, k0, w0])
    fit = least_squares(lambda x: forward(h, x)-observed, start,
                        ftol=1e-14, xtol=1e-14, gtol=1e-14, max_nfev=300)
    assert fit.success and np.max(abs(fit.x-theta)) < 2e-6
    assert theta[3]-abs(theta[1]*theta[4])-m*omega**2 > 0
    assert fit.x[3]-abs(fit.x[1]*fit.x[4])-h/fit.x[0]*fit.x[4]**2 > 0
    names = ('lambda', 'field', 'temp', 'k', 'omega')
    data = dict(h=h, m=m, evaluations=fit.nfev, residual=np.linalg.norm(fit.fun),
                initial_max_error=max(abs(start-theta)), fitted_max_error=max(abs(fit.x-theta)),
                forward_check=max(abs(forward(h, theta)-observed)))
    for prefix, vals in [('true_', theta), ('start_', start), ('fit_', fit.x)]:
        data.update({prefix+key: value for key, value in zip(names, vals)})
    return data


def paired_covariance(m, b, omega, lam, ell):
    covs = []
    for sign in (1, -1):
        k = KAPPA+m*omega**2
        C, _ = exact(m, lam, k, sign*b, omega, T)
        covs.append(covariance(C, ell))
    return block_diag(*covs)


def sign_statistics(m, b, omega, lam, ell):
    """Dimensionless information scale and two witnesses for a signed torque."""
    worlds = []
    witnesses = []
    for w in (omega, -omega):
        parts, static, area = [], [], []
        for sign in (1, -1):
            C, row = exact(m, lam, KAPPA, sign*b, w, T)
            parts.append(covariance(C, ell))
            static.append(C[0][0, 0])
            area.append(row['raw'])
        worlds.append(block_diag(*parts))
        witnesses.append((static[1]-static[0], sum(area)/2))
    kl = relative_entropy(*worlds)
    assert np.allclose(witnesses[0], -np.array(witnesses[1]), atol=1e-10)
    S = 1+ell**2
    V = m+ell**2
    scale = b*b/S**2+m*m/(S*V)
    return dict(m=m, b=b, omega=omega, lam=lam, ell=ell, kl=kl, predicted_scale=scale,
                ratio=kl/scale, variance_difference=witnesses[0][0],
                mean_area=witnesses[0][1])


def relative_entropy(P, Q):
    e = eigvalsh(P, Q)-1
    assert e.min() > -1
    return float(np.sum(e-np.log1p(e))/2)


def radial_checks():
    # U=k*r^2/2 + alpha*r^4/4, B=b0+b2*r^2. Radii need a Jacobian.
    k, alpha, b0, b2, omega, m = 2.8, .8, 1.1, .45, .65, .025
    result = []
    for sign in (-1, 1):
        beta = k+sign*b0*omega-m*omega**2
        zeta = alpha+sign*b2*omega
        def kernel(r):
            return math.exp(-(.5*beta*r*r+.25*zeta*r**4)/T)
        mom = [quad(lambda r: r**p*kernel(r), 0, np.inf, epsabs=1e-12,
                    epsrel=1e-12) for p in (1, 3, 5)]
        Z, r2, r4 = [v[0] for v in mom]
        assert abs(beta*r2+zeta*r4-2*T*Z) < 5e-12
        trig = [(.2, -.3, .1, .4), (1., 1.7, -1.2, 2.), (-.3, 2.1, 1.2, -.5)]
        errors = []
        for record in trig:
            x, v = np.array(record[:2]), np.array(record[2:])
            w = v-omega*J@x
            b = sign*(b0+b2*x@x)
            F = -(k+alpha*x@x)*x+omega*J@x
            gx = -((beta+zeta*x@x)*x+m*omega*J@w)/T
            gv = -m*w/T
            fp = -v@gx+2/m-(F-v+b*J@v)@gv/m+T/m**2*(gv@gv-2*m/T)
            errors.append(abs(fp))
        assert max(errors) < 1e-10
        result.append(dict(sign=sign, beta=beta, zeta=zeta, radial_integrals=mom,
                           rate=omega**2*r2/(T*Z), residuals=errors))
    return dict(k=k, alpha=alpha, b0=b0, b2=b2, omega=omega, m=m, temp=T, checks=result)


PULSE_CENTRE = ("0.182996442731276136807913686582",
                "5.275655666906996666842042945244",
                "0.372042723235951428430714638705")
PULSE_INV = (("-0.00087814451517","-0.00975432553931","-0.15161889109422"),
             ("0.01210681687703","-0.00702293112633","-0.01210681687703"),
             ("-0.00156665741119","-0.00851294712303","-0.30846894528544"))


RECT_CENTRE = ("1.750736703180406688163288516920",
               "5.018964499966855011916137599155")
RECT_INV = (("3.37042748848914","4.85081963081222"),
            ("0.19740681977625","0.98230864986195"))


def pulse_certificate(*, rectangular=False):
    """Rational interval contraction check. No floating point or numerical root finder.

    Interval endpoints are Fractions. Every elementary arithmetic result is
    rounded outward to a fixed decimal grid. Complex boxes are (real,imag).
    Exponentials are bounded by an absolutely convergent Taylor series.
    """
    from fractions import Fraction as Fr
    scale=10**48

    class Ball:
        def __init__(self,x,y=None):
            if isinstance(x,Ball):
                self.l,self.h=x.l,x.h
                return
            u,v=Fr(x),Fr(y if y is not None else x)
            assert u<=v
            self.l=Fr((u*scale)//1,scale)
            self.h=Fr(-((-v*scale)//1),scale)

        def __add__(self,b):
            b=Ball(b)
            return Ball(self.l+b.l,self.h+b.h)

        __radd__=__add__

        def __neg__(self):
            return Ball(-self.h,-self.l)

        def __sub__(self,y):
            return self+(-Ball(y))

        def __rsub__(self,y):
            return Ball(y)+(-self)

        def __mul__(self,b):
            b=Ball(b)
            a=[i*j for i in (self.l,self.h) for j in (b.l,b.h)]
            return Ball(min(a),max(a))

        __rmul__=__mul__

        def bound(self):
            return max(abs(self.l),abs(self.h))

        def reciprocal(self):
            assert self.l>0
            return Ball(1/self.h,1/self.l)

    def add(z,w):
        return z[0]+w[0],z[1]+w[1]

    def mul(z,w):
        return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]

    def times(z,t):
        return z[0]*t,z[1]*t

    one=Ball(1),Ball(0)
    deg=144
    # |z|<=12. For k>=145 the ratio is below 1/10.
    tail=Fr(12**(deg+1)*10,math.factorial(deg+1)*9)
    assert tail < Fr(1,10**80)

    def ebox(z):
        assert sum(x.bound()**2 for x in z)<=144
        # Center the argument first to avoid interval cancellations.
        mid=tuple(Ball((x.h+x.l)/2) for x in z)
        for x in mid:
            assert x.h==x.l
        delta=sum(max(abs(x.l-y.l),abs(x.h-y.l)) for x,y in zip(z,mid))
        assert delta<Fr(1,10**8)
        t=one
        for i in range(deg,0,-1):
            t=add(one,times(mul(mid,t),Fr(1,i)))
        # |exp(z)-exp(mid)| <= exp(12)*delta, and e < 3.
        error=tail+3**12*delta
        return tuple(x+Ball(-error,error) for x in t)

    def pieces(b,x,s):
        g=Ball(1),Ball(-b)
        H=Ball((1-b*b)/(1+b*b)),Ball(2*b/(1+b*b))
        pos,neg=ebox(times(g,x)),ebox(times(g,-x))
        co=times(add(pos,neg),Fr(1,2))
        si=times(add(pos,times(neg,-1)),Fr(1,2))
        As=mul(H,add(co,times(one,-1)))
        Ax=times(mul(H,mul(g,si)),s)
        Bs=x+mul(H,add(neg,times(one,-1)))[0]
        Bx=s*(1-mul(H,mul(g,neg))[0])
        return add(H,times(As,s)),H[0]+s*Bs,As,Ax,Bs,Bx

    def eqs(U):
        s,y,t=U
        a,d,ds,_,hs,_=pieces(Fr(1,2),Ball(6),s)
        b,e,dt,dy,ht,hy=pieces(Fr(2),y,t)
        return [a[0]-b[0],a[1]-b[1],d-e],[
            [ds[0],-dy[0],-dt[0]],[ds[1],-dy[1],-dt[1]],[hs,-hy,-ht]]

    def rect(b,x):
        g=Ball(1),Ball(-b)
        H=Ball((1-b*b)/(1+b*b)),Ball(2*b/(1+b*b))
        z=times(g,x)
        pos,neg=ebox(z),ebox(times(g,-x))
        co=times(add(pos,neg),Fr(1,2))
        si=times(add(pos,times(neg,-1)),Fr(1,2))
        # 2 H / (g x)^2 = 2 H^2 / [(1+b^2)x^2]
        d=times(mul(H,H),2/(1+b*b)*(x*x).reciprocal())
        A=mul(d,add(co,times(one,-1)))
        diff=add(mul(d,mul(g,si)),times(A,-2*x.reciprocal()))
        B=x*Fr(1,3)+mul(d,add(add(neg,times(one,-1)),z))[0]
        return A,diff,B

    def rect_eqs(U):
        A,dx,_=rect(Fr(1,2),U[0])
        D,dy,_=rect(Fr(2),U[1])
        return [A[0]-D[0],A[1]-D[1]],[[dx[0],-dy[0]],[dx[1],-dy[1]]]

    mid,inv,equations=(RECT_CENTRE,RECT_INV,rect_eqs) if rectangular else (
                        PULSE_CENTRE,PULSE_INV,eqs)
    radius=Fr(1,10**16)
    center=[Ball(x) for x in mid]
    box=[v+Ball(-radius,radius) for v in center]
    base,_=equations(center)
    _,deriv=equations(box)
    B=[[Ball(x) for x in row] for row in inv]
    err=max(sum(b*f for b,f in zip(row,base)).bound() for row in B)
    lips=max(sum((int(i==j)-sum(b*f for b,f in zip(row,col))).bound()
                 for j,col in enumerate(zip(*deriv))) for i,row in enumerate(B))
    assert err<radius/10 and lips<Fr(1,10)
    result=dict(radius=str(radius),center=mid,inverse=inv,
                precision_grid=str(scale),taylor_degree=deg,tail_bound=str(tail),
                center_residual_norm_upper=str(err),derivative_norm_upper=str(lips),
                passed=True)
    if rectangular:
        gap=rect(Fr(2),box[1])[2]-rect(Fr(1,2),box[0])[2]
        assert Fr(6726,10000)<gap.l<=gap.h<Fr(6727,10000)
        result['variance_shift_interval']=[str(gap.l),str(gap.h)]
    return result


def shutter_tests():
    """Prony inversion, independent real quadrature, and the matched-pulse pair."""
    import mpmath as mp
    from fractions import Fraction as Fr
    certificate=pulse_certificate()
    a,b=map(Fr,[certificate['center_residual_norm_upper'],certificate['derivative_norm_upper']])
    assert a<Fr(1,10**17) and b<Fr(1,10)
    mp.mp.dps=70
    Ij=mp.j

    def model(m,lam,k,b,w,T,x,s=None):
        g=1-Ij*b
        K=k-Ij*w
        p=-2*K/(g+mp.sqrt(g*g-4*m*K))
        q=-g/m-p
        var=T/(k+b*w-m*w*w)
        a=(Ij*w-q)/(p-q)
        def avg(v,j):
            z=m*x*v
            if not x:
                f=1
            elif s is None:
                f=(mp.sinh(z/2)/(z/2))**2 if j else 2*(mp.expm1(z)-z)/z**2
            else:
                f=1+s*((mp.cosh(z) if j else mp.exp(z))-1)
            return f*mp.exp(j*m*lam*v)
        result=[var*(a*avg(p,j)+(1-a)*avg(q,j)) for j in range(5)]
        result[0]=result[0].real
        return result

    def quadrature(m,lam,k,b,w,T,x,s=None):
        # Real state-space propagator averaged over the lag distribution,
        # with no use of scalar roots or the complex shutter multipliers.
        m,lam,k,b,w,T,x=map(float,(m,lam,k,b,w,T,x))
        A=np.block([[O,m*I],[-k*I+w*J,-I+b*J]])
        S=stationary(m,k,b,w,T)
        if s is None:
            nodes,weights=np.polynomial.legendre.leggauss(28)
            nodes=(nodes+1)/2
            weights=weights*(1-nodes)
        else:
            nodes,weights=[0,1],[1-float(s),float(s)]
        # Positive lags use the mean of both offsets. At lag zero,
        # negative lags require the transpose, hence the real projection.
        E,F=expm(lam*A),np.zeros_like(A)
        C0=0.
        for t,ww in zip(nodes,weights):
            plus=expm(t*x*A)
            F+=ww*(plus+expm(-t*x*A))/2
            C0+=ww*complexpart((plus@S)[:2,:2]).real
        return [C0]+[complexpart((np.linalg.matrix_power(E,j)@F@S)[:2,:2])
                      for j in range(1,5)]

    def poles(C,h):
        _,a,b,c,d=C
        tr,dete=mp.lu_solve(mp.matrix([[b,-a],[c,-b]]),mp.matrix([c,d]))
        diff=mp.sqrt(tr**2-4*dete)
        r,t=sorted([(tr+diff)/2,(tr-diff)/2],key=abs,reverse=True)
        assert abs(r)>abs(t)
        return (mp.log(r)/h,-mp.log(abs(dete)),(b-t*a)/(r*(r-t)),(b-r*a)/(t*(t-r)))

    def recover(C,C2,h):
        pp,lam,slow,fast=poles(C,h)
        pm,_,slow2,fast2=poles(C2,h)
        m=h/lam
        b=(-Ij*(pp-pm)*(1+m*(pp+pm))/(pp+pm)).real
        K=-m*pp**2-(1-Ij*b)*pp
        k,w=K.real,-K.imag
        if abs(mp.im(pp**2))<abs(mp.im(pm**2)):
            pp,slow,fast,b0=pm,slow2,fast2,-b
        else:
            b0=b
        qq=-(1-Ij*b0)/m-pp
        a=(Ij*w-qq)/(pp-qq)
        normalized=slow/a
        def U(p,t):
            z=m*p*t/2
            return (mp.sinh(z)/z)**2 if t else 1
        if abs(pp.imag)>mp.mpf('1e-27'):
            def test(t):
                return mp.sign((pp**2).imag)*(mp.arg(U(pp,t))-mp.arg(normalized))
        else:
            ratio=(fast/(1-a))/normalized
            def test(t):
                return (U(qq,t)/U(pp,t)-ratio).real
        if abs(test(0))<mp.mpf('1e-40'):
            x=mp.mpf(0)
        elif abs(test(lam))<mp.mpf('1e-40'):
            x=lam
        else:
            l,r=mp.mpf(0),lam
            assert test(l)<0<test(r)
            for _ in range(138):
                x=(l+r)/2
                if test(x)<0:
                    l=x
                else:
                    r=x
        temp=(normalized/U(pp,x)).real*(k+b0*w-m*w*w)
        return [m,b,k,w,temp,x,lam]

    def displacement(C,lam,m,b,x,s=None):
        g=1-Ij*b
        H=mp.conj(g)/g
        if s is None:
            A=H*(mp.sinh(g*x/2)/(g*x/2))**2 if x else H
        else:
            A=H*(1+s*(mp.cosh(g*x)-1))
        h=lam*m
        # Add a shared-frame variance intentionally. At lag one it is subtracted.
        noise=mp.mpf('.01')
        z0=2*(C[0]-C[1].real+noise)/h
        z1=(2*C[1]-C[2]-C[0]-noise)/h
        z2,z3=[(2*C[j]-C[j+1]-C[j-1])/h for j in (2,3)]
        R=z3/z2
        F=z2/(R*(1-R)**2)
        G=z1+(2-R)*z2/(1-R)**2
        P=z0/2+(G-R*F).real
        return P,lam*F/P,lam*G.imag/P,abs(R-mp.exp(-g*lam)),A,H.imag

    results=[]
    lam=mp.mpf(1)
    for b,w in [(mp.mpf(0),mp.mpf(0)),(mp.mpf(0),mp.mpf('.5')),
                (mp.mpf(1),mp.mpf('.8')),(1+2*mp.pi,mp.mpf('.1')),
                (-1-2*mp.pi,mp.mpf('-.1'))]:
        for m in map(mp.mpf,('1e-3','1e-5','1e-8')):
            for eta in ['0','.25','.7','1']:
                x=lam*mp.mpf(eta)
                temp,k=mp.mpf('1.3'),mp.mpf(3)
                C=model(m,lam,k,b,w,temp,x)
                D=model(m,lam,k,-b,w,temp,x)
                ref=quadrature(m,lam,k,b,w,temp,x)
                gap=max(abs(complex(cc)-q) for cc,q in zip(C,ref))
                fitted=recover(C,D,m*lam)
                err=max(abs(u-v) for u,v in zip(fitted,[m,b,k,w,temp,x,lam]))
                P,F,G,e,A,H=displacement(C,lam,m,b,x)
                assert gap < 2e-10 and err<mp.mpf('1e-26'),(gap,err)
                results.append(dict(m=float(m),b=float(b),omega=float(w),k=float(k),temp=float(temp),
                                    lam=float(lam),fraction=float(eta),quadrature_gap=gap,
                                    recovered_b=float(fitted[1]),recovered_temp=float(fitted[4]),
                                    recovered_width=float(fitted[5]),prony_gap=float(err),
                                    P_error=float(abs(P-temp/(1+b*b))),A_error=float(abs(A-F)),
                                    imag_H_error=float(abs(H-G)),R_error=float(e)))
    write_csv('shutters.csv',results)

    # Diagnostic with the rational box centre at 70 decimal digits.
    # Covariance subtractions are made before conversion to binary64.
    def blocks(C):
        def entry(a,b):
            i,j=a//2,b//2
            v=C[abs(i-j)]
            if i<j:
                v=mp.conj(v)
            return v.real if a%2==b%2 else (v.imag if a%2 else -v.imag)
        M=mp.matrix(10)
        for i in range(10):
            for j in range(10):
                M[i,j]=entry(i,j)
        return M

    def transform(M,m,ell):
        D=mp.eye(10)
        for i in range(2,10):
            D[i,i-2]=-1
        diag=mp.diag([1/mp.sqrt(1+ell**2)]*2+[1/mp.sqrt(m+ell**2)]*8)
        return diag*D*(M+ell**2*mp.eye(10))*D.T*diag

    s,y,t=map(mp.mpf,PULSE_CENTRE)
    lam=8*mp.pi/3
    pairs=[]
    for xi in [mp.mpf(1),mp.sqrt(2)]:
        for power in range(2,18):
            m=mp.mpf(10)**(-power)
            worlds=[]
            maxgap=0.
            for b,x,a in [(mp.mpf('.5'),mp.mpf(6),s),(mp.mpf(2),y,t)]:
                temp=1+b*b
                w=temp/(4*b)
                k=temp+m*w*w
                cov=[]
                for sign in (1,-1):
                    C=model(m,lam*xi,k,sign*b,w,temp,x,a)
                    if power in (2,5,8):
                        Q=quadrature(m,lam*xi,k,sign*b,w,temp,x,a)
                        maxgap=max(maxgap,max(abs(complex(u)-v) for u,v in zip(C,Q)))
                    cov.append(blocks(C))
                worlds.append(cov)
            assert maxgap<1e-9
            for ell in [mp.mpf('0'),mp.mpf('.1')]:
                kl=mp.mpf(0)
                gapblocks=np.zeros(3)
                for P,Q in zip(*worlds):
                    X=transform(P,m,ell)
                    Y=transform(Q,m,ell)
                    diff=X-Y
                    gapblocks=np.maximum(gapblocks,[float(mp.norm(A)) for A in
                                          (diff[:2,:2],diff[:2,2:],diff[2:,2:])])
                    C0=mp.inverse(Y)*X
                    kl+=(sum(C0[j,j]-1 for j in range(10))-mp.log(mp.det(C0)))/2
                S,V=1+ell**2,m+ell**2
                assert kl>0
                pairs.append(dict(rate_factor=float(xi),m=float(m),ell=float(ell),
                                  pos=gapblocks[0],cross=gapblocks[1],incr=gapblocks[2],
                                  kl=float(kl),kl_scaled_unknown=float(kl*S*V/m**2),
                                  kl_scaled_two_rate=float(kl*V**2/m**2),
                                  quadrature_gap=maxgap if power in (2,5,8) else ''))
    write_csv('pulses.csv',pairs)
    assert max(x['A_error'] for x in results if x['m']==1e-8)<1e-3
    for xi in [1.,float(mp.sqrt(2))]:
        grid=[q for q in pairs if q['rate_factor']==xi and not q['ell']]
        name='kl_scaled_unknown' if xi==1. else 'kl_scaled_two_rate'
        assert abs(grid[-1][name]/grid[-2][name]-1)<.001,grid[-2:]
    # Unknown width and unknown localization variance can trade against
    # one another. Compare keeping the variance versus applying the shift.
    rect_cert=pulse_certificate(rectangular=True)
    def rect_B(b,x):
        g=1-Ij*b
        z=g*x
        return x/3+(2*mp.conj(g)/g*(mp.expm1(-z)+z)/z**2).real

    x1,x2=map(mp.mpf,RECT_CENTRE)
    shift=rect_B(mp.mpf(2),x2)-rect_B(mp.mpf('.5'),x1)
    rc=[]
    for power in (2,4,6,8,10,12,14,16,17):
        m=mp.mpf(10)**(-power)
        worlds=[]
        for b,x in [(mp.mpf('.5'),x1),(mp.mpf(2),x2)]:
            temp=1+b*b
            w=temp/(4*b)
            k=temp+m*w*w
            worlds.append([blocks(model(m,lam,k,sign*b,w,temp,x)) for sign in (1,-1)])
        for compensated in (False,True):
            v1=m
            v2=m*(1+shift*compensated)
            # Use the same invertible coordinates for both models.
            kl=mp.mpf(0)
            for P,Q in zip(*worlds):
                X=transform(P,m,mp.sqrt(v1))
                Y=transform(Q+(v2-v1)*mp.eye(10),m,mp.sqrt(v1))
                M=mp.inverse(Y)*X
                kl+=(sum(M[j,j]-1 for j in range(10))-mp.log(mp.det(M)))/2
            assert kl>0
            rc.append(dict(m=float(m),lam=float(lam),x1=float(x1),x2=float(x2),
                           compensated=int(compensated),var1=float(v1),var2=float(v2),
                           shift=float(shift),kl=float(kl),kl_over_m=float(kl/m)))
    write_csv('rectangle_noise.csv',rc)
    for compensated in (False,True):
        vv=[r['kl_over_m' if compensated else 'kl'] for r in rc if r['compensated']==compensated]
        assert abs(vv[-1]/vv[-2]-1)<.001

    # Exact missing modes. At equilibrium p=-1-i, q=-(1-i)/u.
    # All pulse times in these examples are in units of pi*u.
    # Convolve a two-point killing law with masses on 0,2,4.
    def killer(t):
        return mp.exp(-t)/(1+mp.exp(-t))

    def convolve(A,B):
        return [(x+y,p*q) for x,p in A for y,q in B]

    def eq_moments(u,r,t):
        a=1/(1-Ij*u)
        z=killer(mp.pi)
        pulses=convolve([(0,1-z),(1,z)],[(0,1-r-t),(2,r),(4,t)])
        def avg(f):
            return sum(w*v*f((j-k)*mp.pi) for j,w in pulses for k,v in pulses)
        slow=a*avg(lambda d:mp.exp(-u*(1+Ij)*d))
        var0=avg(lambda d:(a*mp.exp(-u*(1+Ij)*abs(d))+
                           (1-a)*mp.exp(-(1-Ij)*abs(d))).real)
        fast=avg(lambda d:mp.exp(-(1-Ij)*d))
        return slow, var0, abs(fast)

    aliases=[]
    r0,t0,offset=map(mp.mpf,('.05','.04','.2'))
    for u in map(mp.mpf,('.01','.001','1e-5','1e-8')):
        u2=u+u*u*offset
        h=6*mp.pi*u
        assert 5*mp.pi*u2<h
        A,M,f0=eq_moments(u,r0,t0)
        def eqs(r,t):
            B,N,_=eq_moments(u2,r,t)
            return (mp.arg(B/A)/u**2,(N/abs(B)-M/abs(A))/u)
        r,t=mp.findroot(eqs,(r0,t0),tol=mp.mpf('1e-46'))
        B,N,f1=eq_moments(u2,r,t)
        V2=abs(A/B)
        gap=max(abs(A-B*V2),abs(M-N*V2))
        assert 0<r and 0<t and r+t<1 and gap<mp.mpf('1e-44')
        assert max(f0,f1)<mp.mpf('1e-55')
        m,m2=u/(1+u),u2/(1+u2)
        aliases.append(dict(u=float(u),h=float(h),offset=float(offset),r1=float(r0),t1=float(t0),
                            r2=mp.nstr(r,62),t2=mp.nstr(t,62),V2=mp.nstr(V2,62),
                            m1=float(m),m2=float(m2),V2_shift=mp.nstr(V2-1,26),
                            scaled_dm=float((m2-m)/u**2),zero_slow_gap=float(gap),
                            fast_multiplier_max=float(max(f0,f1))))
    write_csv('invisible.csv',aliases)

    # A nonequilibrium exposure can annihilate both fast poles, too.
    # The calibration uses the slow poles from positive lags only.
    driven=[]
    for m in map(mp.mpf,('.001','1e-5','1e-8')):
        h=m*9
        k,w,b,temp=map(mp.mpf,('3','.8','1','1.3'))
        modes=[]
        pulses=[(0,1)]
        for sign in (1,-1):
            g=1-Ij*sign*b
            K=k-Ij*w
            p=-2*K/(g+mp.sqrt(g*g-4*m*K))
            q=-g/m-p
            modes.append((p,q))
            d=mp.pi/abs(q.imag)
            z=killer(-d*q.real)
            pulses=convolve(pulses,[(0,1-z),(d,z)])
        assert max(t for t,v in pulses)<h
        def transfer(q):
            return sum(s*t*mp.exp(q*(x-y)) for x,s in pulses for y,t in pulses)
        ps=[]
        for p,q in modes:
            assert abs(transfer(q))<mp.mpf('1e-55')
            a=(Ij*w-q)/(p-q)
            def amp(j):
                return a*transfer(p)*mp.exp(h*j*p)+(1-a)*transfer(q)*mp.exp(h*j*q)
            ps.append(mp.log(amp(2)/amp(1))/h)
        pp,pm=ps
        D=pp-pm
        B0=-Ij*D/(pp+pm)
        mh=B0.imag/D.real
        bh=(B0-Ij*mh*D).real
        Kh=-mh*pp**2-(1-Ij*bh)*pp
        err=max(abs(mh-m),abs(bh-b),abs(Kh-K))
        assert err<mp.mpf('1e-54')
        driven.append(dict(m=float(m),k=3,b=1,omega=.8,temp=1.3,lam=9,
                           shutter=[(float(x/m),float(s)) for x,s in pulses],
                           difference_real=float(D.real),max_error=float(err)))

    # A pulse pattern which suppresses the fast pole at leading order.
    # Keep the slow cross-moment and the adjacent displacement term.
    # On this submodel the omitted correction is of order m.
    nulls=[]
    lam=mp.mpf(4)
    x=mp.pi
    s=1/(1+mp.cosh(x))
    k,w,temp=map(mp.mpf,('3','.8','1.3'))
    assert abs(1+s*(mp.cosh((1-Ij)*x)-1))<mp.mpf('1e-65')
    for m in map(mp.mpf,('1e-3','1e-5','1e-8')):
        h=m*lam
        C,D=[model(m,lam,k,sign,w,temp,x,s) for sign in (1,-1)]
        pp,pm=[(Q[2]-Q[1])/(h*Q[1].real) for Q in (C,D)]
        bh=(-Ij*(pp-pm)/(pp+pm)).real
        Kh=-(1-Ij*bh)*pp
        Th=C[1].real*(Kh.real-bh*Kh.imag)
        G=(2*C[1]-C[2]-C[0])/h
        lh=Th/(1+bh**2)*(2*bh/(1+bh**2))/G.imag
        z2=(2*C[2]-C[3]-C[1])/h
        err=max(abs(bh-1),abs(Kh-(k-Ij*w)),abs(Th-temp),abs(lh-lam))
        nulls.append(dict(m=float(m),lam=4,b=1,k=3,omega=.8,temp=1.3,x=float(x),s=float(s),
                          z2_abs=float(abs(z2)),lambda_est=float(lh),field_est=float(bh),
                          k_est=float(Kh.real),omega_est=float(-Kh.imag),temp_est=float(Th),
                          max_error=float(err)))
        assert err<100*m and abs(z2)<100*m
    assert nulls[-1]['max_error']<1e-6

    # Randomized probe under full rectangular exposure. Integrate the
    # step response of the augmented real system independently of the
    # two-pole expression for the averaged position covariance.
    active=[]
    nodes,weights=np.polynomial.legendre.leggauss(28)
    nodes=(nodes+1)/2
    weights=weights*(1-nodes)/2
    for m0 in ('1e-3','1e-5','1e-8'):
        m=mp.mpf(m0)
        for b in (-1,1):
            for w0 in ('0','.8'):
                w=mp.mpf(w0)
                rate=2*w*w/(k+b*w-m*w*w)
                for x in (0,lam):
                    C=model(m,lam,k,b,w,temp,x)
                    response=0.
                    for t,weight in zip(nodes,weights):
                        for sign in (-1,1):
                            r=float(lam)+sign*t*float(x)
                            data=exact(float(m),r,float(k),b,float(w),float(temp))[1]
                            response+=weight*r/float(lam)*data['response']
                    raw=float(C[1].imag/(m*lam))
                    area=raw+float(temp)*response
                    d2=float((m*x)**2/12)
                    M=2*float(C[0])
                    coef=M+2*float(temp/m)*d2
                    rhs=4*area**2/float(temp)
                    bound=2*rhs/(coef+np.sqrt(coef**2+4*d2*float(temp)*rhs))
                    assert 0<=bound<=float(rate)+1e-12
                    if not w:
                        assert abs(area)<5e-13
                    elif m0=='1e-8':
                        assert abs(bound-float(rate))<1e-7
                    active.append(dict(m=float(m),lam=float(lam),b=b,k=3,omega=float(w),
                                       temp=1.3,fraction=float(x/lam),ell=0.,M=M,d2=d2,raw=raw,
                                       response=response,area=area,rate=float(rate),bound=bound))
    write_csv('blurred_probe.csv',active)
    equilibrium=max(abs(q['area']) for q in active if not q['omega'])
    gap=max(abs(q['bound']-q['rate']) for q in active if q['m']==1e-8)
    return dict(certificate=certificate,mpmath=mp.__version__,precision=mp.mp.dps,
                rectangles=len(results),pulse_pairs=len(pairs),pulse_center=PULSE_CENTRE,
                rect_certificate=rect_cert,rectangle_noise_cases=len(rc),
                equilibrium_aliases=len(aliases),driven_invisible=driven,
                missing_pole=nulls,active_cases=len(active),active_equilibrium_error=equilibrium,
                active_final_abs_gap=gap,
                rectangle_quadrature_error=max(x['quadrature_gap'] for x in results),
                prony_max_error=max(x['prony_gap'] for x in results),
                pulse_quadrature_error=max(x['quadrature_gap'] for x in pairs if x['quadrature_gap']!=''))


def main():
    scan, aliases, info = [], [], []
    for b in (-1., 1.):
        for w in (0., OMEGA):
            for m in (1e-2, 1e-4, 1e-6):
                for lam in np.geomspace(.025, 30., 91):
                    C, row = exact(m, lam, KAPPA, b, w, T)
                    scan.append(row)
    write_csv('crossover.csv', scan)
    spot = [exact(m, lam, KAPPA, b, w, T, independent=True)[1]
            for m in (.01, .0001, .000001) for b in (-1., 0., 1.) for w in (0., OMEGA)
            for lam in (.2, 1., 4.)]
    write_csv('response.csv', spot)
    fits = [refine(m, b, OMEGA/abs(b), lam)
            for m in (.0001, .00001, .000001) for b in (1., -1., 1.+2*np.pi, -1.-2*np.pi)
            for lam in (.7, 1., 1.3)]
    write_csv('refinement.csv', fits)
    lam = 1.
    for m in np.logspace(-2, -7, 21):
        for b in [1., 1.+2*np.pi, -1., -1.-2*np.pi]:
            w = OMEGA/abs(b)
            C, row = exact(m, lam, KAPPA+m*w*w, b, w, T)
            row.update(passive(C, m*lam))
            G = 1-1j*b
            q = np.exp(-lam*G)
            pred = T/lam*q*(1-q)**2/G**2
            row["z2_limit_real"], row["z2_limit_imag"] = pred.real, pred.imag
            aliases.append(row)
        for noise, ell in (('0.1', .1), ('0.3', .3), ('1.0', 1.), ('sqrt(m)', np.sqrt(m))):
            b2 = 1.+2*np.pi
            P = paired_covariance(m, 1., OMEGA, lam, ell)
            Q = paired_covariance(m, b2, OMEGA/b2, lam, ell)
            assert np.allclose(np.diag(P), np.diag(Q), rtol=0., atol=2e-14)
            kl = relative_entropy(P, Q)
            info.append(dict(m=m, ell=ell, noise=noise, kl=kl, reverse_kl=relative_entropy(Q, P),
                             scaled=kl*ell**4/m**2))
    write_csv('aliases.csv', aliases)
    write_csv('information.csv', info)
    signs = []
    for m in np.logspace(-2, -7, 21):
        for field, b in [('zero', 0.), ('sqrt(m)', np.sqrt(m)), ('fixed', 1.)]:
            for ell in (0., .1, 1.):
                s = sign_statistics(m, b, OMEGA, lam, ell)
                assert s['mean_area'] > 0 and s['variance_difference'] >= 0
                signs.append(dict(field=field, **s))
    write_csv('sign.csv', signs)
    fine = [x for x in aliases if x['m'] < 1.1e-7]
    assert max(abs(x['field_est']-x['b']) for x in fine) < 2e-4
    assert max(abs(x['temp_est']-x['temp']) for x in fine) < 2e-4
    # Off-diagonal frame covariances are unchanged by independent camera noise.
    for row in fine:
        C, _ = exact(row['m'], lam, row['k'], row['b'], row['omega'], T)
        cov = covariance(C, .7)
        for q in (2, 3):
            select = lambda j: np.eye(10)[2*j:2*j+2]
            A = (select(q+1)-select(q))@cov@(select(1)-select(0)).T
            assert np.linalg.norm(A-(2*C[q]-C[q-1]-C[q+1])) < 2e-15
    for label in ('0.1', '0.3', '1.0', 'sqrt(m)'):
        rows = [r for r in info if r['noise'] == label]
        assert len(rows) == 21
        assert abs(rows[-1]['scaled']/rows[-2]['scaled']-1) < .001
    for sign in (-1, 1):
        r = [x for x in fine if sign*x['b']>0]
        assert abs(r[0]['wrapped_est']-r[1]['wrapped_est']) < 1e-4
        assert abs(r[0]['field_est']-r[1]['field_est']) > 6.
    for b in (1., 1.+2*np.pi):
        plus, minus = [[x for x in fine if x['b'] == sign*b][0] for sign in (1, -1)]
        recovered = plus['temp_est']*(1/plus['s']-1/minus['s'])/(2*plus['field_est'])
        assert abs(recovered-OMEGA/b) < 1e-5
    equilibrium = max(abs(x['corrected']) for x in scan if x['omega']==0)
    assert equilibrium < 1e-8
    summary = dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                   shutter_tests=shutter_tests(),
                   max_fitted_error=max(r['fitted_max_error'] for r in fits),
                   max_initializer_error=max(r['initial_max_error'] for r in fits),
                   max_forward_check=max(r['forward_check'] for r in fits),
                   max_equilibrium_residual=equilibrium, radial=radial_checks(),
                   min_sign_ratio=min(s['ratio'] for s in signs),
                   max_sign_ratio=max(s['ratio'] for s in signs),
                   max_identity_error=max(x['identity_error'] for x in spot),
                   max_lyapunov_relative=max(x['lyapunov_rel'] for x in spot),
                   max_recovered_error=max(abs(x['recovered']-x['omega']) for x in spot),
                   max_field_error_fine=max(abs(x['field_est']-x['b']) for x in fine),
                   max_temp_error_fine=max(abs(x['temp_est']-x['temp']) for x in fine))
    Path("checks.json").write_text(json.dumps(summary, indent=2)+'\n', encoding="ascii", newline="\n")
    print({k: v for k, v in summary.items() if k not in ("radial","shutter_tests")})
    print({k: v for k, v in summary["shutter_tests"].items() if k not in
           ("certificate","rect_certificate","pulse_center","missing_pole","driven_invisible")})


if __name__ == "__main__":
    main()
