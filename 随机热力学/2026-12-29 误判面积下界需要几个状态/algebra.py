"""Exact algebra checks for the operators and both support formulas."""
import sympy as s
from pathlib import Path
import json

def record():
    logs={}
    def zero(key,value):
        residue=s.factor(s.cancel(value))
        assert residue==0,(key,residue)
        logs[key]='exact zero'
    t,u,z,c,e,w,l,p,q,r,d,A,k,m=s.symbols('t u z c e w l p q r d A k m',positive=True)
    gamma=2*s.sqrt(3)-3
    astar=2/s.sqrt(3)-1
    T=lambda x:(1-x*x)/(1+3*x*x)
    phi=1-s.sqrt((1-t)/(1+3*t))
    zero('contact variable',T(astar)-(1+s.sqrt(3))/3)
    zero('scalar slack',(1+3*z*z)/(1+z)-2*gamma-3*(z-astar)**2/(1+z))
    zero('cutoff tangent',w-z+(T(z)-T(w))/s.diff(T(w),w)
         -(z-w)**2*(1-3*w*w-6*w*z)/(2*w*(1+3*z*z)))
    zero('third derivative',s.diff(t*phi,t,3)/s.diff(phi,t)-12*(2*t-1)/((1-t)*(1+3*t))**2)
    F=lambda x:T(x)*(1-x)
    F1=lambda x:s.diff(F(x),x)/s.diff(T(x),x)
    poly=p*q*(3*(p*p+3*p*q+q*q)+2)-1
    zero('two contacts',2*(F(q)-F(p))/(T(q)-T(p))-F1(p)-F1(q)
        -(p-q)**2*poly/(8*p*q*(p+q)))
    rem=s.expand((z-p)**2*(z-q)**2*(3*z+(1+3*p*p*q*q)/(2*p*q*(p+q))))
    zero('degree five',rem.coeff(z,5)-3)
    zero('degree one',rem.coeff(z,1)+1)
    zero('degree three',rem.coeff(z,3)+2-poly/(p*q))
    zero('spectral distance',T(z)-T(p)-4*(p*p-z*z)/((1+3*z*z)*(1+3*p*p)))
    K=(u+l-m)/(l*u)
    zero('positive contrast',m*(1-u-l)+l*u-(1-m)**2/(K-1)
         -(1-l)*(1-u)*(m*K-1)/(K-1))
    zero('single contrast',m*(1-m)-(1-m)**2/(k-1)-(1-m)*(m*k-1)/(k-1))
    sig,j,b=s.symbols('sig j b',positive=True)
    zero('sine moment difference',1+4*l*l/s.pi**2-(1+4*l*l/(3*s.pi)**2)-32*l*l/(9*s.pi**2))
    zero('sine test',((j*s.pi)**2+4*l*l)**3/(128*j*j*s.pi**2*l*l)
        -(l/2*(4+(j*s.pi/l)**2))*l/(8*l*j*s.pi/((j*s.pi)**2+4*l*l))**2)
    zero('flux Laplacian',(2*p*q+(p-q)**2)/(p+q)-(2*p*p/(p+q)-(p-q)))
    zero('constant precision',p*p/q+(1-p)**2/(1-q)-1-(p-q)**2/(q*(1-q)))
    v=s.symbols('v')
    zero('rank-one precision',p/q-(1-p)/(1-q)-(p-q)/(q*(1-q)))
    zero('shifted fold',e*(1-((1-e)/(1+e))**2)/(1+((1-e)/(1+e))**2-2*(1-e)/(1+e)*v)
        -e**2/((1-v)/2+e**2*(1+v)/2))
    # Derive the third power coefficient via logarithmic derivatives.
    R=s.sqrt(t*t-b*b)
    logfirst=-j/R-t/R**2
    second=(logfirst**2+s.diff(logfirst,t)).subs(t,1).subs(b**2,1-e**2)
    zero('third power',e**4*second/2-(3-e**2+3*j*e+j*j*e*e)/2)
    Y=1+u*u-2*u*z
    zero('bridge fold',1/(1/c+r*e*(1-u*u)/Y)-c+c*c*r*e*(1-u*u)/(Y+c*r*e*(1-u*u)))
    H=s.sympify(10)+6*s.sqrt(3)
    zero('critical ratio',s.radsimp((2+H)/(2*H)*(1-1/s.sqrt(1+2*H))-gamma).simplify())
    zero('critical tangent',1-3*astar**2-6*astar)
    zero('one ring angle cost',(p-q)**2/(p+q)+4*p*q/(p+q)-(p+q))
    print('Symbolic identities',len(logs))
    (Path(__file__).resolve().parent/'algebra.json').write_text(json.dumps(logs,indent=2)+'\n',
        encoding='utf8',newline='\n')
if __name__=='__main__':
    record()
