"""Two states at exactly (x,s,b)=(1,4,12/25). Directed intervals plus an independent replay."""
from fractions import Fraction as Q
from flint import arb as R, ctx
import json
ctx.prec=384

def ball(q):
    return R(str(q))

def design(h):
    p=h.tanh()
    q=(4*h).tanh()
    J=2/(5*h)
    A=J*(1/p+p+1/q+q)/2
    B=J*(1/p-p+1/q-q)/2
    L=6*(A-B)-2
    assert L>0
    D=(2*A-(A*A-B*B))/L
    assert 0<D<ball('1/4')
    r=J*(1/p+1/q)/2
    d=J*(2*D+r)/((D+r)**2+2*(D+r)*J*r/(5*h).tanh()+(J*r)**2).sqrt()
    u=(1-(1-4*D).sqrt())/2
    rates=[J*(1+p)/(2*p*u),J*(1-p)/(2*p*(1-u)),
           J*(1+q)/(2*q*(1-u)),J*(1-q)/(2*q*u)]
    return 1-d,u,rates

def trial(h):
    return design(h)[0]-ball('12/25')

def search():
    l=Q(53,100)
    r=Q(54,100)
    assert trial(ball(l))>0>trial(ball(r))
    # Keep signed endpoints throughout. The intermediate value theorem suffices.
    for k in range(200):
        z=(l+r)/2
        if trial(ball(z))>0:
            l=z
        elif trial(ball(z))<0:
            r=z
        else:
            raise ArithmeticError('uncertain sign')
    return l,r

def encode(v):
    return [str(v.lower().fmpq()),str(v.upper().fmpq())]

def read(pair):
    l,u=map(ball,pair)
    assert l<=u and u-l<ball('1e-53')
    return l.union(u)

def independent(result):
    # Reconstruct the endpoint signs, the invariant law and the two resolvents.
    a,b=map(ball,result['root'])
    def crossing(h):
        u=design(h)[1]
        E=[(1/((2*j*h).exp()-1)) for j in (1,4)]
        J=2/(5*h)
        f,g=(J*(1+E[0]),J*E[0])
        v,w=(J*(1+E[1]),J*E[1])
        rho=f+w
        c,d=(f*g).sqrt(),(v*w).sqrt()
        X=(u+rho)*(1-u+rho)-c*c-d*d
        Y=2*c*d
        assert X>Y>0
        a0=(X+(X*X-Y*Y).sqrt())/Y
        e=(-5*h).exp()/a0
        # Sum of e^{-|5k+l|h} a0^{-abs(k)}, for 0<=l<=5.
        L=lambda l: ((-l*h).exp()+e*(l*h).exp())/(1-e)
        val=((u*(1-u)+rho*(u*u+(1-u)**2))*L(0)
              +2*u*(1-u)*(c*L(1)+d*L(4)))/(X*X-Y*Y).sqrt()
        return val-ball('12/25')
    assert crossing(a)>0>crossing(b)
    u=read(result['mu0'])
    k,l,h,j=map(read,result['rates'])
    assert min(k,l,h,j)>0
    f,g,v,w=(u*k,(1-u)*l,(1-u)*h,u*j)
    assert ((f-g)-(v-w)).contains(0)
    entropy=(f-g)*(f/g).log()+(v-w)*(v/w).log()
    H00=u+2*(f*f/(f+g)+w*w/(v+w))
    H01=-2*(f*g/(f+g)+v*w/(v+w))
    H11=1-u+2*(g*g/(f+g)+v*v/(v+w))
    m=(u*u*H11-2*u*(1-u)*H01+(1-u)**2*H00)/(H00*H11-H01**2)
    x=2*m/(1-m)
    assert x.contains(1) and entropy.contains(4)
    assert x.rad()<ball('1e-50') and entropy.rad()<ball('1e-50')
    return True

def main():
    a,b=search()
    assert trial(ball(a))>0>trial(ball(b))
    root=ball(a).union(ball(b))
    v,u,rates=design(root)
    assert v.contains(ball("12/25"))
    assert (v-ball('12/25')).rad()<ball('1e-54')
    result={'lambda':1,'x':1,'s':4,'error':'6/25','root':[str(a),str(b)],
            'mu0':encode(u),'rates':[encode(z) for z in rates],
            'order':['A 0 to 1','A 1 to 0','B 1 to 0','B 0 to 1'],
            'bits':ctx.prec,'bisections':200,'approximation':[float(t) for t in [root,u,*rates]]}
    with open('two_states.json','w',encoding='utf8',newline='\n') as f:
        json.dump(result,f,indent=2)
        f.write('\n')
    with open('two_states.json',encoding='utf8') as f:
        assert independent(json.load(f))
    print('Two-state witness, h then mass then four rates',result['approximation'])
if __name__=='__main__':
    main()
