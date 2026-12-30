"""Scalar formulas used in the paper. No optimizer or input data needed."""
import csv
import json
import math
from pathlib import Path

HERE=Path(__file__).resolve().parent

def table(name, rows):
    rows=list(rows)
    assert rows
    with (HERE/(name+'.csv')).open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
        w.writeheader()
        for x in rows:
            assert list(x)==list(rows[0])
            w.writerow(x)

def report(name, data):
    (HERE/(name+'.json')).write_text(
        json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2,allow_nan=False)+'\n',
        encoding='utf-8',newline='\n')

def f(s):
    return 1+s+1/(1+s)

def threshold(a,w,d):
    t=(w-a)*(d-w)
    return t/(2*(a+1)*(d+1)*(1+(w+1)**2)+t)

def target(x,e):
    a,w,d=x
    return f(a)/(1+e), f(w)/(1-e), f(d)/(1+e)

def interpolate(x,y):
    a,w,d=x
    l,k,u=y
    delta=((u-k)/(d-w)-(k-l)/(w-a))/(d-a)
    if not delta>0:
        raise ValueError('Strict curvature required')
    q=w+(u-l)/(d-a)/delta
    v=(d*l-a*u)/(d-a)/delta-w*(a+d)
    if not (q>d and v>0):
        raise ValueError('Outside the sufficient domain q>d, v>0')
    return delta,q,v

def hidden(x,pars,c):
    a,w,d=x
    delta,q,v=pars
    P=(a+c)*(w+c)*(d+c)
    R=v-c*(a+w+d+c)
    return R/(q+c),P/(q+c),1/(delta*(q+c))

def slope(x,pars,c):
    a,w,d=x
    delta,q,v=pars
    t=a+w+d
    P=(a+c)*(w+c)*(d+c)
    P1=(a+c)*(w+c)+(w+c)*(d+c)+(d+c)*(a+c)
    r=v-c*(t+c)
    z=c*(q+c)
    # E' times the positive factor r^2 z^2
    return (P1*z-P*(q+2*c))*r*r+(P1*r+P*(t+2*c))*z*z

def weak(x,pars,c):
    b,m,rho=hidden(x,pars,c)
    return m*(1/b+1/c),rho*(1+1/b+m/b**2),b,m,rho

def float_solution(x,e):
    a,w,d=x
    if e>=threshold(a,w,d):
        return (0.,)*6
    p=interpolate(x,target(x,e))
    delta,q,v=p
    lo=0.
    hi=2*v/(sum(x)+math.sqrt(sum(x)**2+4*v))
    for _ in range(72):
        u=(lo+hi)/2
        if slope(x,p,u)>0:
            hi=u
        else:
            lo=u
    return (u,)+weak(x,p,u)

def two(b,m,rho,c,r,sqrt=math.sqrt):
    """Minimum at fixed reciprocal pole. Use real or multiprecision inputs."""
    R=r*rho
    if not (c>0 and b>R>=0 and m>0):
        raise ValueError('Infeasible two-mode parameters')
    p=m/c
    k=(b+c)*(b+p)+R*(1-c-p-2*b)+2*R*R
    u=2*R*(b-R)/(k+sqrt(k*k-4*R*R*(b-R+p)*(b-R)))
    J=p/(1-u*u)
    t=b-R-u*u*J
    if not (t>0 and 0<=u<1):
        raise ArithmeticError('Lost strict positivity')
    j=sqrt(c*J)
    E=R+J+(R+(R-u*J)**2+c*J)/t
    return E,u,j,t

def peak(a,w,c):
    return (1-c)*(w-a)**2/((1+a)**2*(w+c)*((w+1)**2+1))

def tangent(a,c):
    return 1+(1-c)/(1+a)**2, (a+c)**2/(1+a)**2

def system(a,w,c,e):
    """Three equations for the sharp unrestricted design at positive noise."""
    b,m=tangent(a,c)
    F=(w+1)**2+1
    return ((1-e)*(1-c)*(w-a)**2-2*e*(1+a)**2*(w+c)*F,
            2*(w+c)*F-(w-a)*(F+2*(w+c)*(w+1)),
            (a*w-c*c)*b*b-c*c*((a+w+2*c)*b+m))
