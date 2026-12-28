"""Quadratic SGD and velocity reset. Exact algebra first, then an independent simulation."""
from itertools import combinations, product
from pathlib import Path
import platform
import csv
import json
import sympy as sp
import numpy as np

F = sp.Rational
I = sp.eye(2)
O = sp.zeros(2)
V = sp.Matrix([[1, F(1,4)], [F(1,4), 1]])
b = F(1,4)
H = sp.diag(F(3,4), F(7,4))
A = (1+b)*I-H
U = (A*V-b*V*A)/(1-b**2)
Q = (1-b**2)*V-U*A+b*A*U
P0 = H.inv()/2
Q0 = 3*V/4
FINE = A.row_join(-b*I).col_join(I.row_join(O))
S = V.row_join(U).col_join(U.T.row_join(V))
J = I.col_join(O)
SEED = 314159
N = 120000


def write_csv(path, rows):
    with Path(path).open('w', newline='', encoding='ascii') as f:
        wr = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator='\n')
        wr.writeheader()
        wr.writerows(rows)


def exact():
    assert (FINE*S*FINE.T+J*Q*J.T-S).is_zero_matrix
    assert S.is_positive_definite and Q.is_positive_definite and Q0.is_positive_definite
    assert I-P0*H == I/2
    assert FINE**6 == sp.eye(4)/64
    assert U[0,1]-U[1,0] == F(1,3)
    assert Q[0,1] == F(65,192)
    def rate(M, beta, noise, lag, cov):
        arrow = lag-lag.T
        diff = (1-beta)*(arrow*M-M*arrow)
        c2 = M*lag-beta*cov
        rev = ((1+beta**2)*cov+M*cov*M+beta*(c2+c2.T)
               -lag.T*M-M*lag-beta*(M*lag.T+lag*M))
        assert rev-noise == diff
        ans = sp.trace(noise.inv()*diff)/2
        assert ans == (M[0,0]-M[1,1])**2*noise[0,1]*cov[0,1]/noise.det()
        return ans
    micro = rate(A,b,Q,U,V)
    assert rate(I/2,0,Q0,V/2,V) == 0
    rows = []
    for lag in range(25):
        C = (FINE**lag*S)[:2,:2]
        alt = V/2**lag
        if lag % 6 == 0:
            assert C == alt
        rows.append(dict(lag=lag, c11=C[0,0], c12=C[0,1], c21=C[1,0], c22=C[1,1],
                         arrow=C[0,1]-C[1,0], alt11=alt[0,0], alt12=alt[0,1]))
    write_csv('lags.csv', rows)
    velocity = 2*V-U-U.T
    diff = (I.row_join(-I))
    resets = []
    for delay in range(1, 13):
        B = (FINE**(delay-1))[:2,:2]
        cov = b**2*B*velocity*B.T
        assert cov.is_zero_matrix == (delay % 3 == 0)
        # Covariance of a single run reset at the start of the delay.
        R = I.row_join(O).col_join(I.row_join(O))
        L = FINE**delay*R
        post = (L*S*L.T)[:2,:2]
        for i in range(delay):
            K = (FINE**i)[:2,:2]
            post += K*Q*K.T
        assert (L-FINE**delay)[:2,:] == -b*B*diff
        resets.append(dict(delay=delay, var1=cov[0,0], var2=cov[1,1], cross=cov[0,1],
                           contrast=sp.trace(cov), reset11=post[0,0],
                           reset12=post[0,1], reset22=post[1,1]))
    assert resets[0]['contrast'] == F(1,4)
    assert resets[0]['reset11'] == F(17,20) and resets[0]['reset22'] == F(27,20)
    assert resets[5]['contrast'] == 0 and resets[5]['reset11'] == 1
    write_csv('reset.csv', resets)
    cov6 = O.copy()
    alt6 = O.copy()
    for i in range(6):
        K = (FINE**i)[:2,:2]
        cov6 += K*Q*K.T
        alt6 += Q0/4**i
    assert cov6 == alt6 == (1-F(1,4096))*V
    D = sp.diag(-F(1,2), F(1,2))
    P3 = (I-D)*H.inv()
    q3 = V-D*V*D
    assert q3.is_positive_definite and P3.is_positive_definite
    assert (FINE**3)[:2,:] == (D**3).row_join(O)
    cov3, alt3 = O.copy(), O.copy()
    for i in range(3):
        K = (FINE**i)[:2,:2]
        cov3 += K*Q*K.T
        alt3 += D**i*q3*D**i
    assert cov3 == alt3 == V-D**3*V*D**3
    assert (D**3*V)[0,1]-(D**3*V)[1,0] == -F(1,16)
    assert Q[0,1] != q3[0,1] and q3[0,1] == F(5,16)
    micro0 = rate(D,0,q3,D*V,V)
    coarse = rate(D**3,0,cov3,D**3*V,V)
    assert micro != micro0 and min(micro, micro0) > coarse/3 > 0
    # A colored-gradient alternative, indistinguishable even at unit stride.
    R = sp.diag(F(1,2), F(2,3))
    L = sp.diag(F(1,3), F(1,4))
    bc = F(1,6)
    Ac = R+L
    Hc = (1+bc)*I-Ac
    Pc = (I-R)*Hc.inv()
    assert R*L == bc*I and I-Pc*Hc == R
    assert Pc.is_positive_definite and Hc.is_positive_definite
    Uc = (Ac*V-bc*V*Ac)/(1-bc**2)
    qc = (1-bc**2)*V-Uc*Ac+bc*Ac*Uc
    assert qc.is_positive_definite and Uc != Uc.T
    # A non-reversible stride-seven pair with the SAME loss, scalar learning rate
    # and no preconditioner. Work in Q[t]/(t^3+4t^2+3t-1), t=beta.
    t = sp.Symbol('t')
    poly = t**3+4*t**2+3*t-1
    assert sp.Poly(poly,t).count_roots(F(24,100),F(25,100)) == 1
    normalized = sp.Matrix([[1+t,-1],[1,0]])
    assert (normalized**7-I).applyfunc(lambda v: sp.rem(v, poly, t)).is_zero_matrix
    # On t in (0.24,0.25), the diagonal innovation dominates the off-diagonal.
    diag_min = (1-F(1,4)**2)*(1-F(1,4))
    off_max = (1+F(1,4)*(1+F(1,4))**3/(1-F(1,4)))/8
    assert diag_min > off_max
    b7 = float(sp.nroots(poly)[2])
    assert .24 < b7 < .25
    r7 = np.sqrt(b7)
    v7 = np.array([[1., .125],[.125, 1.]])
    a7 = np.diag([r7,-r7])*(1+b7)
    d7 = a7/(1+b7)
    u7 = (a7@v7-b7*v7@a7)/(1-b7**2)
    q7 = (1-b7**2)*v7-u7@a7+b7*a7@u7
    alt7 = v7-d7@v7@d7
    f7 = np.block([[a7,-b7*np.eye(2)],[np.eye(2),np.zeros((2,2))]])
    err7 = np.max(abs(np.linalg.matrix_power(f7,7)[:2,:]-
                      np.hstack((np.linalg.matrix_power(d7,7),np.zeros((2,2))))))
    assert err7 < 1e-14
    # Recover the scalar memory and full innovation matrix from a matched final step.
    contrast_moment = b*(V-U.T)
    beta_rec = sp.trace(b*b*velocity)/(2*sp.trace(contrast_moment))
    assert beta_rec == b
    B_rec = ((A-b*I)*V)*V.inv()
    assert B_rec == I-H
    U_rec = (V-contrast_moment/beta_rec).T
    assert U_rec == U
    assert (1-beta_rec**2)*V-U_rec*A+beta_rec*A*U_rec == Q
    return dict(H=H, stationary=V, lag_one=U, innovation=Q, no_memory_step=P0,
                no_memory_gradient=P0.inv()*Q0*P0.inv(), innovation_alt=Q0,
                six_step_noise=cov6, velocity=velocity, covariance_reset_last=resets[0],
                stride_three=dict(transition=D, step=P3, innovation=q3, noise3=cov3,
                                  rate_momentum=micro, rate_alternative=micro0, rate_saved=coarse),
                colored=dict(beta=bc, H=Hc, P=Pc, R=R, L=L, Q=qc, U=Uc),
                stride_seven=dict(polynomial=poly, beta=b7, A=a7.tolist(), Q=q7.tolist(),
                                  Q0=alt7.tolist(), error=err7, fine_arrow=u7[0,1]-u7[1,0],
                                  coarse_arrow=r7**7/4, low=diag_min, high=off_max,
                                  rate_momentum=(a7[0,0]-a7[1,1])**2*q7[0,1]*v7[0,1]/np.linalg.det(q7),
                                  rate_alternative=4*b7*alt7[0,1]*v7[0,1]/np.linalg.det(alt7)))


def identities():
    x, y, r = sp.symbols('x y r')
    d = (1-r**2)**2+r*(x*x+y*y)-(1+r*r)*x*y
    p, q = (x-r*y)/(1-r*r), (y-r*x)/(1-r*r)
    assert sp.simplify(1-r*r-p*y+r*x*p-d/(1-r*r)) == 0
    assert sp.expand(d-((1-r*r)**2-(1-r)**2*x*y+r*(x-y)**2)) == 0
    # Symmetric determinant of the scalar recurrence and amplitude.
    assert sp.factor((1-r*r)**2*(x*x-4*r)-((1+r*r)*x-2*r*y)**2+4*r*d) == 0
    assert sp.factor((p**2-x*p+r)*(1-r*r)**2-r*d) == 0
    # Lag-three blind spot in which lag nine reveals the arrow.
    a = sp.sqrt(3)/2
    M = sp.diag(a,-a)
    beta = F(1,2)
    V3 = sp.Matrix([[1,F(1,8)],[F(1,8),1]])
    U3 = (M*V3-beta*V3*M)/(1-beta**2)
    Q3 = (1-beta**2)*V3-U3*M+beta*M*U3
    assert Q3.is_positive_definite
    T3 = M.row_join(-beta*I).col_join(I.row_join(O))
    S3 = V3.row_join(U3).col_join(U3.T.row_join(V3))
    assert S3.is_positive_definite and (T3*S3*T3.T+J*Q3*J.T-S3).applyfunc(sp.simplify).is_zero_matrix
    vals = []
    for n in (0, 1, 2, 3):
        C = (T3**(3*n)*S3)[:2,:2]
        vals.append(sp.simplify(C[0,1]-C[1,0]))
    assert vals[:3] == [0,0,0] and vals[3] == 3*sp.sqrt(3)/256
    return dict(Q3=Q3, third_lag=vals, algebra='four polynomial identities checked')


def scalar_power(a, beta, k):
    z, w = F(1), a
    for _ in range(k):
        z, w = w, a*w-beta*z
    return z


def classifications():
    rows, total = [], 0
    # Ratios include resonances of order 2,3,4,6 as well as real and repeated roots.
    for beta in (F(0), F(1,9), F(1,4), F(4,9), F(9,16)):
        values = sorted(set([F(j,6) for j in range(-9,10) if abs(F(j,6)) < 1+beta]
                            +[0, sp.sqrt(beta), -sp.sqrt(beta), 2*sp.sqrt(beta), -2*sp.sqrt(beta)]))
        for k in range(1,13):
            for x, y in combinations(values,2):
                total += 1
                x, y = F(x), F(y)
                # Cross entries normalized by their common same-time value.
                a = [F(1),(x-beta*y)/(1-beta**2)]
                c = [F(1),(y-beta*x)/(1-beta**2)]
                for _ in range(3*k-1):
                    a.append(x*a[-1]-beta*a[-2])
                    c.append(y*c[-1]-beta*c[-2])
                blind = all(a[i*k] == c[i*k] for i in (1,2,3))
                if not beta:
                    pred = x**k == y**k
                else:
                    bx = scalar_power(x,beta,k-1)
                    by = scalar_power(y,beta,k-1)
                    res = bx == by == 0 and scalar_power(x,beta,k) == scalar_power(y,beta,k)
                    pred = bool((x == -y and k%2 == 0) or res)
                assert blind == pred, (beta, k, x, y)
                if blind:
                    rows.append(dict(beta=beta, x=x, y=y, stride=k, opposite=int(x == -y)))
    write_csv('blind.csv', rows)
    return dict(total=total, blind=len(rows), other_than_opposites=sum(not a['opposite'] for a in rows))


def inverse_checks():
    """Symbolic checks independent of the Monte Carlo replay."""
    h,c,eta,beta=sp.symbols('h c eta beta', positive=True)
    t=eta*h
    a=1+beta-t
    q=(1-beta)/(1+beta)*((1+beta)**2-a*a)
    assert sp.factor(q/h-2*(1-beta)*eta+(1-beta)/(1+beta)*eta**2*h)==0
    assert sp.factor((1-(1-t)**2-q)/(2*h)-beta*eta+beta*eta**2*h/(1+beta))==0
    assert sp.factor(1-(2*(1-beta)*eta)**2/(4*(1-beta)*eta**2/(1+beta))-beta**2)==0
    # Compare only the original covariance with the intervention endpoint.
    interventions=[]
    rejected=[]
    for step,momentum in product((F(1,3),F(2,3),1),(F(0),F(1,7),F(1,4),F(3,4))):
        M=(1+momentum)*I-step*H
        lag=(M*V-momentum*V*M)/(1-momentum**2)
        noise=(1-momentum**2)*V-lag*M+momentum*M*lag
        if not noise.is_positive_definite:
            assert (step,momentum)==(1,F(3,4)) and noise.det()<0
            rejected.append(dict(step=step,beta=momentum,Q=noise,determinant=noise.det()))
            continue
        joint=V.row_join(lag).col_join(lag.T.row_join(V))
        L=I.row_join(-I)*momentum
        forward=M.row_join(-momentum*I)
        clear=(I-step*H).row_join(O)
        assert forward-clear==L
        base=forward*joint*forward.T
        assert base+noise==V
        half=base+noise/2
        reset=clear*joint*clear.T+noise
        D=L*joint*L.T
        R=clear*joint*L.T
        def line(Y):
            u,v=[Y[i,i]/(H[i,i]*V[i,i]) for i in (0,1)]
            slope=(u-v)/(H[1,1]-H[0,0])
            return u+slope*H[0,0],slope
        aa,bb=line(2*(V-half))
        bh=sp.sqrt(1-aa**2/(4*bb))
        eh=aa/(2*(1-bh))
        assert (bh,eh)==(momentum,step)
        e,f=line((V-reset)/2)
        if not momentum:
            assert not e and not f and D==O
        else:
            bh=(-1+sp.sqrt(1+4*e**2/f))/2
            assert bh==momentum and e/bh==step
            G=sp.Matrix(2,2,sp.symbols('x0:4'))
            solution=sp.solve(list(G*V+V*G-D),list(G),dict=True)[0]
            G=G.subs(solution)
            assert G==momentum**2*step*H/(1+momentum)
            u,v=[R[i,i]/(G[i,i]*V[i,i]) for i in (0,1)]
            intercept=u+(u-v)*G[0,0]/(G[1,1]-G[0,0])
            assert 1/intercept==momentum
        interventions.append(dict(step=step,beta=momentum,h1=H[0,0],h2=H[1,1],c=F(1,2),
                                  batch11=half[0,0],batch22=half[1,1],batch12=half[0,1],
                                  clear11=reset[0,0],clear22=reset[1,1],clear12=reset[0,1],
                                  intercept_batch=aa,slope_batch=-bb,intercept_clear=e,
                                  slope_clear=-f,d11=D[0,0],d12=D[0,1],d22=D[1,1]))
    write_csv('interventions.csv',interventions)
    isotropic=[]
    for b0,t0 in [(F(1,4),F(10,17)),(F(1,2),F(3,17))]:
        u=1-t0/(1+b0)
        noise=(1-b0**2)*(1-u**2)
        S1=sp.Matrix([[1,u,0],[u,1,0],[0,0,noise]])
        R=sp.Matrix([[1+b0-t0,-b0,1],[1-t0,0,1]])
        L=sp.Matrix([[1,-1]])*R
        end=R*S1*R.T
        assert S1.is_positive_definite
        assert (L*S1*L.T)[0]==F(1,17) and (R*S1*L.T)[1]==F(14,289)
        isotropic.append(dict(beta=b0,eta=t0,noise=noise,pair=end))
    assert isotropic[0]['pair']==isotropic[1]['pair']

    # Failure of the shorter linear solve. Reduce the recurrence modulo
    # the defining polynomial by validating the stronger identities.
    x=sp.Symbol('x')
    P=lambda z:64*z**4-224*z**3+252*z**2-98*z+7
    assert P(F(9,100))>0>P(F(1,10))
    rho=(4*x*x-5)/(3*(4*x*x-3))
    M=sp.diag(x,-x)
    Vx=sp.Matrix([[1,rho],[rho,1]])
    X=[Vx,(M*Vx-Vx*M/2)*F(4,3)]
    for _ in range(5):
        X.append((M*X[-1]-X[-2]/2).applyfunc(sp.factor))
    row=sp.Matrix([[1,1]])
    assert (row*X[3]).is_zero_matrix
    assert (row*X[6]-P(x*x)*row/(12*(4*x*x-3))).applyfunc(sp.factor).is_zero_matrix

    # Two scalar-step positive-momentum optimizers at stride six.
    # The scaled companion roots have real sums sqrt(3),1 and 0,-1.
    z=3+2*sp.sqrt(3)
    assert sp.simplify(z*(z-1)-(z+1)*(z-sp.sqrt(3)))==0
    for p,sgn in [(sp.sqrt(3),-1),(1,1),(0,-1),(-1,1)]:
        K=sp.Matrix([[p,-1],[1,0]])
        assert (K**6-sgn*I).applyfunc(sp.simplify).is_zero_matrix
    r=float((z-sp.sqrt(z*z-4))/2)
    vals=[]
    for p,q in ((np.sqrt(3),1.),(0.,-1.)):
        m=r*np.diag([p,q])
        v=np.array([[1.,.125],[.125,1.]])
        u=(m@v-r*r*v@m)/(1-r**4)
        noise=(1-r**4)*v-u@m+r*r*m@u
        assert np.min(np.linalg.eigvalsh(noise))>0
        rate=(m[0,0]-m[1,1])**2*noise[0,1]/8/np.linalg.det(noise)
        vals.append(dict(A=m.tolist(),Q=noise.tolist(),rate=float(rate)))
    assert vals[0]['rate']<vals[1]['rate']
    arrow=-r**6/4
    # One independent adjacent saved pair per realization. Wick's formula.
    variance=2*(1-.125**2)+2*r**12*(1+.125**2)
    return dict(interventions=len(interventions),rejected=rejected,isotropic=isotropic,rank_poly=str(P(x)),
                rank_identity=True,six=dict(z=str(z),r=r,beta=r*r,second_step=float(z/(z-sp.sqrt(3))),
                rho=.125,models=vals,arrow=arrow,arrow_variance=variance,
                one_se_n=float(variance/arrow**2)))


def two_archives():
    """End-to-end inversion from two arrays of covariances. The recovery
    receives neither the true mode basis nor cross-archive observations."""
    seed=314161
    rng=np.random.default_rng(seed)
    def build(M,b,q,k,l):
        # Solve an independent discrete Lyapunov equation by vectorization.
        n=len(M)
        eye=np.eye(n)
        z=np.zeros_like(M)
        companion=np.block([[M,-b*eye],[eye,z]])
        cov=np.block([[q,z],[z,z]])
        S=np.linalg.solve(np.eye(4*n*n)-np.kron(companion,companion),cov.ravel()).reshape(2*n,2*n)
        assert np.linalg.norm(S-companion@S@companion.T-cov)<1e-12
        return {s:[(np.linalg.matrix_power(companion,j*s)@S)[:n,:n] for j in range(5)]
                for s in (k,l)}
    def sym(M):
        return (M+M.T)/2

    def solve(archives):
        V=archives[next(iter(archives))][0]
        scores=[]
        for s,(v,x,y,z,w) in archives.items():
            a=np.sum(x*x-v*y)
            d=np.sum(y*y-x*z)
            assert a>=-1e-10 and d>=-1e-10
            scores.append((a,d,s))
        a,d,s=max(scores)
        n=len(V)
        ranks=[]
        splits=0
        if a<1e-10:
            b=0.
            s=next(s for s in archives if s%2)
            mat=archives[s][1]@np.linalg.inv(V)
            vals,vec=np.linalg.eigh(sym(mat))
            M=(vec*(np.sign(vals)*abs(vals)**(1/s)))@vec.T
        else:
            b=(d/a)**(1/s)
            T=[]
            for s,fs in archives.items():
                L=np.hstack(fs[1:4])
                ranks.append(np.linalg.matrix_rank(L[:,:2*n],tol=1e-10))
                R=np.hstack([fs[j+2]+b**s*fs[j] for j in range(3)])
                assert np.linalg.matrix_rank(L,tol=1e-12)==n
                T.append(sym(R@np.linalg.pinv(L)))
            k,l=list(archives)
            groups=[]
            # Split joint eigenspaces only when an eigenvalue differs.
            def blocks(vals):
                chunks=np.split(np.arange(len(vals)),np.nonzero(np.diff(vals)>2e-7)[0]+1)
                return chunks
            values,ev=np.linalg.eigh(T[0])
            for ix in blocks(values):
                D=ev[:,ix]
                v,W=np.linalg.eigh(sym(D.T@T[1]@D))
                for iy in blocks(v):
                    groups.append((D@W[:,iy],np.mean(values[ix]),np.mean(v[iy])))
            M=np.zeros_like(V)
            for B,t,u in groups:
                P=B@B.T
                ur=t/(2*b**(k/2))
                vr=u/(2*b**(l/2))
                if abs(ur)>1+1e-7:
                    sign=np.sign(ur if k%2 else vr)
                    value=sign*2*np.sqrt(b)*np.cosh(np.arccosh(abs(ur))/k)
                    M+=value*P
                    continue
                if abs(abs(ur)-1)<1e-7:
                    ur=np.sign(ur)
                ang=np.arccos(np.clip(ur,-1,1))
                # Resolve interior aliases by both traces and, if needed,
                # the independent projections of the first lag residual.
                cand=[]
                for sign,j in product((1,-1),range(-1,k+1)):
                    t0=(2*np.pi*j+sign*ang)/k
                    if (-1e-9<=t0<=np.pi+1e-9 and abs(np.cos(l*t0)-vr)<1e-6
                        and all(abs(v0-t0)>1e-7 for v0 in cand)):
                        cand.append(t0)
                assert 1<=len(cand)<=2,(k,l,cand,ur,vr,b)
                cand.sort(key=lambda t0: abs(np.cos(t0)),reverse=True)
                x=2*np.sqrt(b)*np.cos(cand[0])
                if len(cand)==1:
                    M+=x*P
                else:
                    splits+=1
                    y=2*np.sqrt(b)*np.cos(cand[1])
                    coeff=np.array([[b**((s-1)/2)*np.sin(s*t0)/np.sin(t0)
                                     for t0 in cand] for s in (k,l)])
                    data=[P@(archives[s][1]-tmat@V/2) for s,tmat in zip((k,l),T)]
                    pr=np.linalg.solve(coeff,np.array(data).reshape(2,-1))[0].reshape(n,n)
                    W,v,_=np.linalg.svd(pr)
                    good=W[:,v>1e-7]
                    X=good@good.T
                    M+=x*X+y*(P-X)
        U=(M@V-b*V@M)/(1-b*b)
        Q=(1-b*b)*V-U@M+b*M@U
        return M,b,Q,splits,ranks,scores

    rows=[]
    def run(name,modes,b,q,k,l):
        n=len(modes)
        rot=np.linalg.qr(rng.standard_normal((n,n)))[0]
        M=(rot*np.asarray(modes))@rot.T
        noise=rot@q@rot.T
        assert np.linalg.eigvalsh(noise)[0]>0 and max(abs(np.array(modes)))<1+b
        data=build(M,b,noise,k,l)
        M2,b2,q2,splits,ranks,scores=solve(data)
        E=[np.linalg.norm(M-M2),abs(b-b2),np.linalg.norm(noise-q2)]
        assert max(E)<1e-6,(name,modes,b,k,l,E)
        rows.append(dict(name=name,n=n,beta=b,k=k,l=l,d0k=scores[0][0],d0l=scores[1][0],
                         d1k=scores[0][1],d1l=scores[1][1],short_rank_k=ranks[0] if ranks else '',
                         short_rank_l=ranks[1] if ranks else '',splits=splits,
                         A_gap=E[0],beta_gap=E[1],Q_gap=E[2]))
    for n,b,(k,l) in product((2,3,5),(0.,.25,.55,.78),((2,3),(3,4),(3,5),(4,5),(5,7))):
        for trial in range(3):
            vals=rng.uniform(-.91,.91,n)*(1+b)
            # Avoid nearly zero eigenvalues in the numerical odd-root check.
            if b==0.:
                vals=np.where(abs(vals)<.19,.19,vals)
            L=rng.standard_normal((n,n))
            run('random',vals,b,np.eye(n)+L@L.T/n,k,l)
    for k,l in [(2,3),(3,4),(3,5),(4,5),(5,7)]:
        for b in [.25,.55,.78]:
            r=2*np.sqrt(b)
            u,v=np.pi*abs(1/k-1/l),np.pi*(1/k+1/l)
            run('double_trace',r*np.cos([u,v,v]),b,np.eye(3)+.125*np.ones((3,3)),k,l)
            run('resonance',r*np.cos([np.pi/k,np.pi/k]),b,np.eye(2)+.1*np.ones((2,2)),k,l)
            run('root_boundary',[r,-r,r],b,np.eye(3)+.1*np.ones((3,3)),k,l)
    t=min(z.real for z in np.roots([64,-224,252,-98,7]))
    rho=(4*t-5)/(3*(4*t-3))
    diag=(2.25-t)/3
    off=(.75+3*t)*rho
    run('short_rank_failure',[np.sqrt(t),-np.sqrt(t)],.5,np.array([[diag,off],[off,diag]]),3,2)
    assert rows[-1]['short_rank_k']==1
    assert all(q['splits'] for q in rows if q['name']=='double_trace')
    write_csv('archives.csv',rows)
    return dict(seed=seed,cases=len(rows),double_trace=sum(q['name']=='double_trace' for q in rows),
                max_A_gap=max(q['A_gap'] for q in rows),max_beta_gap=max(q['beta_gap'] for q in rows),
                max_Q_gap=max(q['Q_gap'] for q in rows),rank_failure=rows[-1])


def near_resonance():
    """Compare full Gaussian records. Form the difference before diagonalizing
    so that very small KL values do not require a trace-logdet subtraction."""
    import mpmath as mp
    mp.mp.dps=65
    th0=2*mp.pi/7
    b0=2*mp.cos(th0)-1
    rows=[]
    def stable_term(x):
        if abs(x)<.001:
            return x*x*(.5+x*(-1/3+x*(.25+x*(-.2+x/6))))
        return x-np.log1p(x)

    for sign in (-1,1):
        for power in range(2,10):
            delta=mp.mpf(sign)/10**power
            theta=th0+delta
            def equation(b):
                return (mp.cos(7*theta)+(1-b)/(1+b)*mp.cot(theta)*mp.sin(7*theta)
                        -(2*mp.cos(theta)/(1+b))**7)
            beta=mp.findroot(equation,b0)
            assert 0<beta<1 and abs(equation(beta))<mp.mpf('1e-58')
            x=2*mp.sqrt(beta)*mp.cos(theta)
            z=(x/(1+beta))**7
            # Independent microscopic recursion, keeping all 7*j steps.
            f=[mp.mpf(1),x/(1+beta)]
            g=[mp.mpf(1),x/(1-beta)]
            for i in range(7*63-1):
                f.append(x*f[-1]-beta*f[-2])
                g.append(x*g[-1]-beta*g[-2])
            assert abs(f[7]-z)<mp.mpf('1e-60')
            for tag,rho in (('zero',mp.mpf(0)),('fixed',mp.mpf('.125')),
                            ('shrinking',abs(delta))):
                diag=(1-beta)/(1+beta)*((1+beta)**2-x*x)
                off=rho*((1-beta*beta)**2+(1+beta)**2*x*x)/(1-beta*beta)
                d=x/(1+beta)
                assert diag>abs(off) and 1-d*d>(1+d*d)*abs(rho)
                d0=2*(f[7]**2-f[14]+rho*rho*(g[7]**2-g[14]))
                skew=2*rho*(g[7]-z)/(1-rho*rho)
                C0,change=[],[]
                for j in range(64):
                    s=(-1)**j
                    v=z**j
                    u=f[7*j]-v
                    w=rho*(g[7*j]-v)
                    C0.append([[v,rho*v],[s*rho*v,s*v]])
                    change.append([[u,w],[s*w,s*u]])
                M=np.arange(64)
                diff=M[:,None]-M
                def toeplitz(seq):
                    blocks=np.asarray(seq,float)[np.abs(diff)]
                    blocks=np.where((diff>=0)[:,:,None,None],blocks,blocks.swapaxes(2,3))
                    return blocks.transpose(0,2,1,3).reshape((128,128))
                cov,pert=toeplitz(C0),toeplitz(change)
                chol=np.linalg.cholesky(cov)
                J=np.linalg.solve(chol,pert)
                rel=np.linalg.solve(chol,J.T)
                assert np.linalg.norm(rel-rel.T)<1e-13
                # The leading submatrix of a Cholesky whitening is the
                # whitening of that prefix. Measure several record lengths.
                for n in (3,8,24,64):
                    t=np.linalg.eigvalsh(rel[:2*n,:2*n])
                    kl=sum(stable_term(v) for v in t)/2
                    scale=n*float(rho*rho*delta**2+delta**4)
                    assert kl>0 and np.min(t)>-1
                    rows.append(dict(sign=sign,power=power,delta=float(delta),rho_case=tag,
                                     rho=float(rho),n=n,beta=float(beta),a=float(x),
                                     alt_step=float(1/(1+beta)),Q11=float(diag),Q12=float(off),
                                     matching_gap=float(abs(f[7]-z)),d0=float(d0),skew=float(skew),
                                     kl=float(kl),normalized=float(kl/scale)))
    write_csv('near.csv',rows)
    slopes=[]
    for sign,tag,n in product((-1,1),('zero','fixed','shrinking'),(3,8,24,64)):
        last=[s for s in rows if s['sign']==sign and s['rho_case']==tag and s['n']==n]
        slope=np.log10(last[-2]['kl']/last[-1]['kl'])
        assert abs(slope-(2 if tag=='fixed' else 4))<2e-5
        slopes.append(dict(sign=sign,configuration=tag,n=n,last_decade_slope=float(slope),
                           normalized=last[-1]['normalized']))
    return dict(precision=mp.mp.dps,mpmath=mp.__version__,count=len(rows),slopes=slopes,
                max_matched_diagonal_error=max(r['matching_gap'] for r in rows),
                min_normalized=min(r['normalized'] for r in rows),
                max_normalized=max(r['normalized'] for r in rows))


def simulation():
    """Use fresh innovations at each step and the same innovations in the two reset arms."""
    gen = np.random.default_rng(SEED)
    state = gen.multivariate_normal(np.zeros(4), np.array(S, float), size=N)
    delta = 2*V-U-U.T
    K = np.array(A, float)
    noise = np.array(Q, float)
    rows = []
    for delay in (1,2,3,4,5,6):
        x, old = state[:,:2], state[:,2:]
        y, prev = x.copy(), x.copy()
        for _ in range(delay):
            xi = gen.multivariate_normal(np.zeros(2), noise, size=N)
            x, old = x@K-float(b)*old+xi, x
            y, prev = y@K-float(b)*prev+xi, y
        obs = np.sum((x-y)**2, axis=1)
        B = (FINE**(delay-1))[:2,:2]
        truth = float(b*b*sp.trace(B*delta*B.T))
        se = obs.std(ddof=1)/np.sqrt(N)
        assert abs(obs.mean()-truth) < 6*se+1e-25
        rows.append(dict(delay=delay, n=N, seed=SEED, exact=truth,
                         simulated=obs.mean(), se=se))
    write_csv('simulation.csv', rows)
    return dict(seed=SEED, trials=N, maximum_z=max(abs(r['simulated']-r['exact'])/r['se']
                for r in rows if r['exact']))


def non_gaussian():
    """Independent Rademacher components mixed by the Cholesky factor of Q."""
    seed = SEED+1
    rng = np.random.default_rng(seed)
    n, burn = 40000, 36
    K = np.array(A, float)
    L = np.linalg.cholesky(np.array(Q, float))
    x = np.zeros((n,2))
    old = x.copy()
    for _ in range(burn+1):
        xi = (2*rng.integers(0, 2, size=x.shape)-1)@L.T
        y = x@K-float(b)*old+xi
        z = x@(K-float(b)*np.eye(2))+xi
        if _ < burn:
            old, x = x, y
    diff = y-z
    beta = float(np.sum(diff*diff)/(2*np.sum(diff*x)))
    B = np.linalg.solve(x.T@x, x.T@z).T
    res = z-x@B.T
    q = res.T@res/n
    u = x.T@(x-diff/beta)/n
    errors = dict(beta=abs(beta-float(b)), B=np.linalg.norm(B-np.array(A-b*I,float)),
                  Q=np.linalg.norm(q-np.array(Q,float)), U=np.linalg.norm(u-np.array(U,float)))
    assert max(errors.values()) < .04
    return dict(seed=seed, n=n, burn=burn, beta=beta, B=B.tolist(), Q=q.tolist(),
                U=u.tolist(), errors=errors,
                moments={k: (val.T@val/n).tolist() for k, val in
                         [('joint_x_y_reset',np.column_stack((x,y,z)))]})


if __name__ == '__main__':
    report = dict(python=platform.python_version(), numpy=np.__version__, sympy=sp.__version__,
                  exact=exact(), identities=identities(), grid=classifications(),
                  simulation=simulation(), non_gaussian=non_gaussian(),inverse=inverse_checks(),
                  two_archives=two_archives(),near=near_resonance())
    def fmt(x):
        if isinstance(x, sp.MatrixBase):
            return x.tolist()
        if isinstance(x, np.integer):
            return int(x)
        return str(x)
    Path('checks.json').write_text(json.dumps(report, indent=2, default=fmt)+'\n',
                                   encoding='ascii', newline='\n')
    print(report['identities'], report['grid'], report['simulation'])
