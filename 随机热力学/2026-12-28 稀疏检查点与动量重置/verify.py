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
                  simulation=simulation(), non_gaussian=non_gaussian())
    def fmt(x):
        if isinstance(x, sp.MatrixBase):
            return x.tolist()
        return str(x)
    Path('checks.json').write_text(json.dumps(report, indent=2, default=fmt)+'\n',
                                   encoding='ascii', newline='\n')
    print(report['identities'], report['grid'], report['simulation'])
