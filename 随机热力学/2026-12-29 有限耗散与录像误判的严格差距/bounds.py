"""Floating-point evaluation of the spectral relaxation and physical witnesses.

All times a=sigma*T/4. The functions return twice the Bayes error.
The separate Arb script certifies the printed benchmark. No inputs on disk.
"""
from math import atan, cos, exp, expm1, pi, sqrt, tanh, erfc, inf, e
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ive

def root(m):
    if m <= 1:
        raise ValueError("z*coth(z) needs m>1 for a positive root")
    if m > 23:
        return m  # double precision only
    return brentq(lambda z: z/tanh(z)-m, 1e-12, m+1, xtol=1e-14)

def brown(a):
    return erfc(sqrt(a))

def block(a, m):
    return 1-2*a/root(m+2*a)

def area(a, m):
    return exp(-2*a/m) if 2*a<=m else m/(2*a*e)

def pair(d):
    """Contacts of exp(-x)-c/x with its common tangent, v-u=d."""
    if d==0:
        return 3.,3.,13.5*exp(-3),.5*exp(-3),-5*exp(-3)
    if d < 0.1:
        from mpmath import mp
        with mp.workdps(45):
            h=mp.mpf(d)
            r=mp.exp(-h)
            u=h*(1-(1+h)*r)/(h-2+(h+2)*r)
            v=u+h
            c=mp.exp(-u)*(1-r)*u*u*v*v/(h*(v+u))
            s=c/v**2-mp.exp(-v)
            b=mp.exp(-v)-s*v-c/v
            return tuple(map(float,(u,v,c,s,b)))
    r=exp(-d)
    u=d*(1-(1+d)*r)/(d-2+(d+2)*r)
    v=u+d
    c=exp(-u)*(-expm1(-d))*u*u*v*v/(d*(v+u))
    s=c/v**2-exp(-v)
    b=exp(-v)-s*v-c/v
    return u,v,c,s,b

def window(a, x):
    """Mass, first and reciprocal moment of z=a(1+y^2) over z<x."""
    if x<=a:
        return 0.,0.,0.
    if x==inf:
        return 1.,inf,.5/a
    y=sqrt((x-a)/a)
    t=atan(y)
    return 2*t/pi, 2*a*y/pi, (t+y/(1+y*y))/(pi*a)

def spend(a,u,v):
    """Additional inverse moment used by mixing at the contacts."""
    if v<=a: return 0.
    high=window(a,v)
    low=window(a,u)
    return ((high[0]-low[0])*(1/u+1/v)
            -(high[1]-low[1])/(u*v) if v!=inf else (1-low[0])/u) -(high[2]-low[2])

def contacts(a,m):
    assert a>0 and m>1
    budget=(m-1)/(2*a)
    if m>=2 and 2*a<=m:
        u=2*a/m
        return u,inf,u*u*exp(-u),0.,(1-u)*exp(-u)
    if spend(a,1.,inf)<=budget:
        u=brentq(lambda x: spend(a,x,inf)-budget,min(a,1)*1e-6,1.,xtol=1e-14)
        return u,inf,u*u*exp(-u),0.,(1-u)*exp(-u)
    def gap(d): return spend(a,*pair(d)[:2])-budget
    hi=max(8.,2*a)
    while gap(hi)<0:
        hi*=4
        if hi>1e20:
            raise ArithmeticError("use the limiting contact formula at the transition")
    return pair(brentq(gap,0.,hi,xtol=1e-13))

def dual(a,m,params):
    u,v,c,s,b=params
    if v<=a: return brown(a)+c*(m-1)/(2*a)
    lo,hi=window(a,u),window(a,v)
    solid=lambda t: 2/pi*exp(-a/cos(t)**2)
    f=quad(solid,0,lo[0]*pi/2,epsabs=1e-14)[0]
    if v<inf:
        f+=quad(solid,hi[0]*pi/2,pi/2,epsabs=1e-14)[0]
    return (f+c*((m-1)/(2*a)+hi[2]-lo[2])+b*(hi[0]-lo[0])
            +(s*(hi[1]-lo[1]) if v<inf else 0.))

def spectral(a,m):
    if m==1: return brown(a)
    return dual(a,m,contacts(a,m))

def affinity(a,m):
    """Item 15, independently solved with a contact separation."""
    if m==1: return exp(-a)
    if a<=m: return exp(-a/m)
    def gap(d):
        u,v=pair(d)[:2]
        return (u+v)*a-m*u*v-a*a
    # At a contact x=a/R, (a/u-1)(1-a/v)=m-1.
    hi=8.
    while gap(hi)<=0: hi*=2
    u,v=pair(brentq(gap,0.,hi))[:2]
    l,h=a/v,a/u
    assert 0<l<1<h
    return ((h-1)*l*exp(-v)+(1-l)*h*exp(-u))/(h-l)

def ring(a,m):
    if m==1: return brown(a)
    z=root(m)
    w=exp(-z)
    # Skellam difference at zero and twice its negative tail.
    r=2*a/z/tanh(z)
    x=r*2*w/(1+w*w)
    n=max(10,int(38/z)+3)
    k=np.arange(n+1)
    val=ive(k,x)*np.exp(-z*k)
    return exp(x-r)*(val[0]+2*val[1:].sum())
