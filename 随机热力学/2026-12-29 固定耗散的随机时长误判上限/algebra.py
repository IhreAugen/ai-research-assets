"""Exact identities for the proof and integral constants, using polynomial moments."""
import json
import sympy as sp
r,u,a,t,x,p,H,Z,m,M,s,w,L=sp.symbols('r u a t x p H Z m M s w L',real=True)
pi=sp.pi
rows={}

def zero(name,expr):
    assert name not in rows
    v=sp.factor(sp.cancel(sp.together(expr)))
    assert v==0,(name,v)
    rows[name]='0'

def moment(poly,var,rate,length=None,endpoint=None):
    out=0
    for (degree,),coef in sp.Poly(sp.expand(poly),var).terms():
        if not rate:
            base=length**(degree+1)/(degree+1)
        else:
            base=sp.factorial(degree)/sp.Integer(rate)**(degree+1)
            if length is not None:
                tail=sum((rate*length)**k/sp.factorial(k) for k in range(degree+1))
                base*=1-tail*endpoint
        out+=coef*base
    return sp.expand(out)

def conv(poly,other):
    # One-dimensional polynomial times exponential convolution with a constant included.
    P=sp.expand(poly*other.subs(r,t-r))
    return sp.expand(moment(P,r,0,t))

def main():
    q=sp.symbols('q',positive=True)
    f,g=sp.symbols('f g')
    zero('rank one',1/(2/x+1)-x/(x+2))
    zero('conditional blocks',1/(q+1)*(q+1)/(q+1+w)/(1-q/(q+1+w))-1/(1+w))
    zero('block clock',1-2*q/(q+1)/(x+2)-x/(x+2)-2/(x+2)/(q+1))
    zero('Jensen remainder',(x/(1+x)-p/(1+p))*(1+x)**2-(x-p)-(p-x)**2/(1+p))
    zero('reciprocal expansion',1/p-1-(1-p)-(p-1)**2/p)
    zero('bias clipping',q/2*((f-g)+p*(f+g))**2-
         q*p/(2*m)*((f-g)+m*(f+g))**2-
         q/2*((1-p/m)*(f-g)**2+p*(p-m)*(f+g)**2))
    a1,a2=sp.symbols('a1 a2')
    E=lambda b: ((f-g)+b*(f+g))**2/2
    zero('split increases clock form',p*E(a1)+(1-p)*E(a2)-E(p*a1+(1-p)*a2)
         -p*(1-p)*(a1-a2)**2*(f+g)**2/2)
    # e^(-z)=r and e^(-H)=u. Eliminate x with cosh H = cosh z + x p sinh z.
    sh=lambda b:(1/b-b)/2
    ch=lambda b:(1/b+b)/2
    pp=sh(r)/ch(r)
    xx=sp.factor((ch(u)-ch(r))/(pp*sh(r)))
    b=sp.factor(xx*pp*sh(r)/sh(u)*(1+u*r)/(1-u*r))
    zero('ring Poisson kernel',(1-b)**2*(1+2*xx+xx**2*pp**2)-1)
    zero('cosine covariance for t>=u',(r/u-r*u)/(2*sh(r)*sh(u))-2*r*r/(1-r*r))
    zero('V in negative exponentials',(sh(r)*ch(r)-t)/(2*sh(r)**4)+2*r*r/(1-r*r)
           -2*r*r*(1-r**4-4*t*r*r)/(1-r*r)**4-2*r*r/(1-r*r))
    zero('Fejer energy',moment((t-r)**2+(t-r-1)**2,r,-2,t,1/a**2)
           -(1/a**2-1)/2+t**2)
    # Polynomial-exponential moments of the tapered test.
    df=[(1,(1+a)**2),(2,-a-r-1),(0,a*a*r-a*a-a)]
    R=sum(moment(c*d,r,i+j,t,a**(i+j)) for i,c in df for j,d in df)
    rat=sp.Rational
    closed=(-a**6/12+a**5*(-5*t/6-rat(65,72))
        +a**4*(t**3/3-t**2/4-31*t/24+rat(11,288))
        +a**3*(-t**2-t/3+rat(11,9))
        +a**2*(t+rat(1,36))-23*a/72+rat(5,288))
    zero('finite taper second moment',R-closed)
    zero('limiting exponential profile',R.subs(a,0)-rat(5,288))
    I=t*(1+a)+2*(a-1)
    C=(1+a*a+4*a)*t+3*a*a-3
    zero('taper coefficient',(I*I/M-C).subs(t,M+2)-1+2*M*a-(3+16/M)*a*a)
    h=1+3*r/2+3*r**2
    J=moment(h*h,r,4)
    zero('profile J',J-rat(143,128))
    zero('profile power',2+4*J-rat(207,32))
    g=t-2*moment(h,r,2,t,a)+a*conv(h,h)
    A=3*t**5/10+3*t**4/4+19*t**3/8+9*t**2/2+11*t/2+rat(13,4)
    zero('profile convolution',g-(t-rat(13,4)+a*A))
    B=sp.diff(A,t)-2*A
    V=moment(1,t,2)+2*moment(B,t,4)+moment(B**2,t,6)
    zero('profile variance',V-rat(245,186624))
    # A real 2x2 noncommuting pencil with exact rational entries.
    D=sp.diag(3,2)
    A=sp.Matrix([[2,sp.I],[-sp.I,0]])
    I=sp.eye(2)
    Z=sp.I*A-D
    P=(r*I-A)**2+D**2+sp.I*(A*D-D*A)
    check=(sp.I*r*I-Z).conjugate().T*(sp.I*r*I-Z)-P
    for i,c in enumerate(check):
        zero('factor entry '+str(i),c)
    data={'identities':rows,'count':len(rows),'profile_J':str(J),'profile_V':str(V),
          'prefactor':str(sp.N(sp.exp(-2-4*J)/V,24))}
    with open('identities.json','w',encoding='utf8',newline='\n') as file:
        json.dump(data,file,indent=2)
        file.write('\n')
    print(len(rows),'symbolic identities, scaled lower constant',data['prefactor'])

if __name__=='__main__':
    main()
