"""Independent replay using only the CSV, exact rational endpoints and Arb."""
from fractions import Fraction as Q
from flint import arb as B, ctx
import csv
import json
ctx.prec=472

def ball(v):
    return B(str(Q(v)))

def check(row):
    def root(id):
        a,b=(ball(row[id+'_'+side]) for side in ('left','right'))
        assert 0<a<b and b-a< B('1e-46')
        return a,b,a.union(b)
    def contains(id,v):
        lo,hi=ball(row[id+'_lo']),ball(row[id+'_hi'])
        assert lo<v<hi and Q(row[id+'_hi'])-Q(row[id+'_lo'])<=Q(4,10**40),id
    x=ball(row['x'])
    M=ball(row['M'])
    assert Q(row['x'])*Q(row['s'])==2*Q(row['M'])
    s=ball(row['s'])
    assert M>1 and x>0
    l,r,z=root('z')
    assert l-M*l.tanh()<0<r-M*r.tanh()
    l,r,w=root('w')
    assert l-(M+s)*l.tanh()<0<r-(M+s)*r.tanh()
    l,r,a=root('a')
    lim=s*(x+1)/2
    def sign(v):
        return (v-lim)*(2*v).cosh()-(2*v).sinh()/2+lim
    assert sign(l)<0<sign(r)
    V=(a.sinh()*a.cosh()-a)/(2*a.sinh()**4)+2/((2*a).exp()-1)
    # Sum the tilted Poisson kernel on the cyclic walk.
    H=(z.cosh()+x*z.tanh()*z.sinh()).acosh()
    ring=x*z.tanh()*z.sinh()/H.sinh()/((z+H)/2).tanh()
    old=1-1/(1+x)
    caps={'V':1-1/(1+x-V),'J':1-1/((x+2)*w.tanh()),
          'G':1-(s/(s+4)).sqrt()+x-2/s}
    ca=(a+(1-(-2*a).exp())/2)/a.sinh()**2
    ra=(a+a.tanh())/(2*a.sinh()**2)
    caps['P']=(x-V/(1+2*ca-ra))/(1+x)
    T=M+1
    caps['F']=old-(1-old)*(old*(1+1/M)*(-T).exp()/(1+(1+T)*(-T).exp()))**2
    for tag,c in [('N',B(1)),('H',B(4)/3)]:
        t=M+c
        e=(-t).exp()
        A=old*(1+c/M)*c*e
        V=(1-e*e)/2-2*(t*e)**2
        caps[tag]=old-(1-old)*A*A/(V+(1+e*(1+2*t))*A)
    # Direct integration by moments instead of the expanded polynomial.
    t=M+2
    a0=(-t).exp()
    C=(1+4*a0+a0*a0)*t+3*a0*a0-3
    A=x*(1-2*M*a0+(3+16/M)*a0*a0)
    D=(1-a0)**2/2
    W=2*C+D*(1-a0*a0-2*a0*t+D)/a0
    def moment(k,l):
        if not k:
            return t**(l+1)/(l+1)
        if not l:
            return (1-(-k*t).exp())/k
        return (l*moment(k,l-1)-t**l*(-k*t).exp())/k
    # Terms (exponent, degree, weight) of exp(-r) g'(r).
    poly=[(1,0,(1+a0)**2),(2,0,-a0-1),(2,1,-1),(0,1,a0*a0),(0,0,-a0*a0-a0)]
    E=sum(c*d*moment(i+k,j+l) for i,j,c in poly for k,l,d in poly)/a0**2-2*C*C
    caps['T']=old-(A/(1+x))**2/((1+x)*E+W*A)
    if M<2:
        l,r,u=root('u')
        def eq(v):
            # With v=2 theta / pi the original equation reduces to this one.
            return 1+(B.pi()*v).sin()/B.pi()+(1-v)*(B.pi()*v).cos()-M
        assert eq(l)>0>eq(r) and r<1
        angle=B.pi()*(1-u)/2
        A=4/s
        caps['C']=1-(1-u)/(1+A*angle.sin()**2)-(1-2/B.pi()*
           (angle.tan()*(1+A).sqrt()).atan())/(1+A).sqrt()
    else:
        assert not row['u_left'] and not row['u_right']
        caps['C']=old
    best=caps[row['active']]
    assert all(k==row['active'] or best<v for k,v in caps.items())
    assert 0<ring<best<old<1
    for key,v in dict(caps,ring=ring,cap=best,old=old,gain=old-best,width=best-ring).items():
        contains(key,v)
    assert 0<50*ring-ball(row['error_percent_lo'])<B('2.1e-8')
    assert 0<ball(row['error_percent_hi'])-50*best<B('2.1e-8')

def run():
    with open('bounds.csv',encoding='utf8',newline='') as f:
        rows=list(csv.DictReader(f))
    expect={(Q(j,4),Q(k,10000)) for j in (1,2,4,8,16,40,80,200,400,1000)
            for k in (10001,10100,10500,11000,12500,15000,19000,20000,25000,40000)}
    expect.update((Q(1),Q(j,100)) for j in range(101,251))
    assert len(rows)==len(expect)==242
    for row in rows:
        expect.remove((Q(row['x']),Q(row['M'])))
        check(row)
    assert not expect
    neg=[]
    for k,v in [('M','8'),('x','-1'),('z_right','1'),('w_left','1'),('a_left','0'),
                ('u_right','0'),('ring_hi','0'),('cap_lo','1'),('gain_hi','0'),
                ('error_percent_lo','0'),('error_percent_hi','50'),('active','G')]:
        altered=rows[0].copy()
        altered[k]=v
        try:
            check(altered)
        except AssertionError:
            neg.append(k)
        else:
            raise ValueError('corruption accepted: '+k)
    result={'rows':len(rows),'Arb_bits':ctx.prec,'tamper_rejections':neg,
        'active_caps':{k:sum(r['active']==k for r in rows) for k in 'CJVGPFNHT'}}
    with open('replay.json','w',encoding='utf8',newline='\n') as f:
        json.dump(result,f,indent=2)
        f.write('\n')
    print(result)
if __name__=='__main__':
    run()
