"""Validate the stored genus-two numerical tables. No documents are modified."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import csv
from pathlib import Path
import numpy as np

def table(name,expected):
    path=Path(__file__).resolve().parent/(name+'.csv')
    with path.open(encoding='utf8') as f:
        r=[{k:(v if k=='kind' else float(v)) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(r)==expected,(name,len(r),expected)
    for row in r:
        assert all(np.isfinite(v) for k,v in row.items() if k!='kind')
    return r
def showmax(name,data,keys):
    print(name,len(data),*(f'{key} max={max(abs(x[key]) for x in data):.3g}' for key in keys))
def gap(data,n1,n2,keys,control):
    left={tuple(x[k] for k in control):x for x in data if x['n']==n1}
    right={tuple(x[k] for k in control):x for x in data if x['n']==n2}
    assert left.keys()==right.keys()
    return {k:max(abs(left[s][k]-right[s][k]) for s in left) for k in keys}
def run():
    s=table('spectrum',168)
    w=table('window',276)
    t=table('terminal',144)
    a=table('adapted',360)
    p=table('profile',300)
    showmax('spectrum',s,['area_error','angle_error','residual','imag'])
    showmax('window',w,['dual_gap','residual'])
    showmax('terminal',t,['krylov_change','diff_check'])
    showmax('adapted',a,['dual_gap','krylov_change','odd_max'])
    showmax('profile',p,['dual_gap'])
    print('positive-component min', min(x['min_sign_fraction'] for x in w))
    print('adapted 6/8',gap(a,6,8,['ratio','scaled','waist','traverse','k2','z'],['ell','u']))
    print('profile 6/8',gap(p,6,8,['scaled','waist','traverse'],['ell','kappa']))
    print('ordinary 10/14',gap(t,10,14,['ratio','k2','z'],['ell','u']))
    print('ordinary 8/12',gap(s,8,12,['scaled'],['ell','kind','a','b']))
    for x in s:
        if x['ell'] in [.3,.03,.001] and x['n']==12:
            print('spectrum',x['ell'],x['kind'],x['a'],x['b'],round(x['scaled'],7),round(x['target'],7))
    print('ell   L  d  p  ratio(1)  ratio(5)  nodes')
    for x in a:
        if x['u']==1 and x['n']==8:
            y=next(y for y in a if y['ell']==x['ell'] and y['n']==8 and y['u']==5)
            print(x['ell'],*(round(x[k],7) for k in ('scaled','waist','traverse','ratio')),round(y['ratio'],7),int(y['nodes']))
    print('n=14 vs 8, ratio u=5')
    for x in t:
        if x['u']==5 and x['n']==14:
            y=next(y for y in a if y['ell']==x['ell'] and y['n']==8 and y['u']==5)
            print(x['ell'],round(x['ratio'],7),round(y['ratio'],7))
    assert max(x['dual_gap'] for x in p)<1e-5
    assert max(x['krylov_change'] for x in a)<5e-5
    assert max(x['odd_max'] for x in a)<5e-5
    assert max(x['residual'] for x in s)<.0001
    assert max(abs(x['imag']) for x in s)<1e-5
    assert min(x['min_sign_fraction'] for x in w)>.99
    for x in a:
        if x['ell']==1e-6:
            assert abs(x['ratio']-x['ratio_target'])<.02
            assert abs(x['waist']-.25)<.005
    g=table('gates',1080)
    showmax('stations',g,['dual_gap','krylov_change','odd_max'])
    print('stations 6/8',gap(g,6,8,['gap_scaled','stationary_core','proba','k2','ratio'],['ell','u','kind']))
    assert max(x['dual_gap'] for x in g)<1e-5
    assert max(x['krylov_change'] for x in g)<1e-5
    assert max(x['odd_max'] for x in g)<1e-5
    for x in g:
        if x['ell']==1.e-6:
            for k in ('ratio','k2','proba','gap_scaled'):
                assert abs(x[k]-x[k.replace('_scaled','')+'_target'])<.025
        if x['u']==1 and x['n']==8 and x['ell'] in [.03,.001,1.e-5,1.e-6]:
            print('station',x['ell'],x['kind'],*(round(x[k],6) for k in
                  ('gap_scaled','stationary_core','proba','k2','ratio','ratio_target')))
    cc=table('control',1080)
    rr=table('rounding',30)
    showmax('local',cc,['mass_error','residual','principal','dual_gap','krylov_change','odd_max'])
    showmax('midpoint',rr,['dual_gap','pressure_residual','entropy_residual','midpoint_residual'])
    print('local 6/8',gap(cc,6,8,['gap_scaled','stationary_core','proba','k2','ratio','pressure_scaled'],['ell','u','kind']))
    print('midpoint 6/8',gap(rr,6,8,['pressure','waist','kappa','midpoint_residual'],['ell']))
    assert max(x['dual_gap'] for x in rr)<1e-5
    assert max(abs(x['midpoint_residual']) for x in rr)<1.
    assert max(abs(x['entropy_residual']) for x in rr)<1.
    assert max(abs(x['pressure_residual']) for x in rr)<.2
    for k in ['mass_error','residual','principal','dual_gap','krylov_change','odd_max']:
        assert max(abs(x[k]) for x in cc)<1e-5
    for x in cc:
        assert 0<=x['entropy_loss_scaled']<=.1*x['eps']
        if x['ell']==1.e-6:
            for k in ('ratio','k2','proba','gap_scaled'):
                assert abs(x[k]-x[k.replace('_scaled','')+'_target'])<.025
        if x['u']==1 and x['n']==8 and x['ell']==1e-6:
            print('local',x['ell'],x['kind'],*(round(x[k],6) for k in
                  ('entropy','pressure_scaled','energy_gain_scaled','stationary_core','proba','ratio')))
    pa=table('parity',720)
    showmax('parity',pa,['krylov_change','proba_check'])
    print('parity 6/8',gap(pa,6,8,['sum_rule','mean','odd_winding','parity'],['ell','u','kind']))
    for x in pa:
        assert x['krylov_change']<1.e-5 and x['proba_check']<1.e-5
        if x['ell']==1.e-6:
            assert abs(x['sum_rule']-1)<.025 and abs(x['odd_winding'])<1.e-5
            if x['n']==8 and x['u']==1.:
                print('parity',x['kind'],*(round(x[k],6) for k in
                      ('parity','mean','k2','sum_rule')))
    print('All checks passed.')
if __name__=='__main__':
    run()
