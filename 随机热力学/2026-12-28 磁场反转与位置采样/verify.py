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
    print({k: v for k, v in summary.items() if k != "radial"})


if __name__ == "__main__":
    main()
