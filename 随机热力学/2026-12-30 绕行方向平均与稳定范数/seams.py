"""A conservative constant ledger. Each line checks an explicit loss bound.
The analytic lower estimate uses all disjoint odd-even pairs of tori.
"""
from tables import Ball as A, Q, emit, pair, record
import math
pi=A.pi()
delta=Q(1,2**44)
a=8192*delta**2
checks=[]
def le(key,x,y):
    x=A(x)
    y=A(y)
    assert x<y or (x-y).is_zero(),(key,x,y)
    checks.append({'inequality':key,**pair('lhs',x,18),**pair('rhs',y,18)})

def ledger():
    # Two mouths at most per torus. Inflation counted even over the holes.
    le('two inflations',2*16*pi*49,8192)
    le('seam area lower',4,5*49)
    le('cutoff comass at r=3',1+3*2,7)
    le('extension amplitude',(A(8)/3).sqrt()/(2*pi),Q(1,3))
    le('torus mean bulk norm',((1+a)/(1-32*pi*delta**2)).sqrt(),2)
    le('projection to cut form',A(7)/3+a,4)
    # |grad phi| <= 15/sqrt(8) sqrt(1+1/4) by comparing the two derivatives.
    le('phi',15/(4*A(8).sqrt()),2)
    le('gradient phi',15*A(Q(5,4)).sqrt()/A(8).sqrt(),6)
    le('horizontal derivative M before t integral',(2*2+8*6)/A(2),26)
    le('transverse derivative M',2,2)
    le('fixed strip trace squared',8*32*(A(16)/9+A(1)/4),32**2)
    le('initial ring fluctuation',2*3,6)
    le('radial log factor',(3/A(delta)).log().sqrt(),6)
    # sqrt(2) from the map of pairwise differences on disjoint endpoints.
    le('terminal plus initial plus integrated transverse',(32+6+6+4)*A(2).sqrt(),200)
    le('integrated longitudinal',52*A(2).sqrt(),120)
    le('D comparison pair factor',4*A(2).sqrt(),8)
    le('D comparison mean perturbation',2*A(2).sqrt(),4)
    le('paired H sum',(2*A(1+a)).sqrt(),2)
    le('current discrepancy coefficient',A(1+a).sqrt(),2)
    le('V/u ledger',2+4*208+2*120*64,2**15)
    le('conditional difference floor',A(1)/4,4*(1-1/A(2).sqrt())/3)
    le('mean gap with distortion',A(1)/64,A(1)/24-17*a)
    le('Cauchy lower prefactor',Q(1,2**42),Q(1,64*2**15)**2)
    le('area and Gram loss',3*a,Q(1,2**73))
    le('lower remainder',Q(1,2**44),(Q(1,2**42)-3*a)/2)
    emit('losses',checks)

def rows():
    res=[]
    for p in (2,3,4,5,8,16,32,63,128,512,4096):
        # For r_i=|z_i| the exact mean difference of a pair, divided by E r_i.
        mean=A(Q(3,2)).gamma()*A(p).gamma()/A(Q(2*p+1,2)).gamma()
        contrast=(p//2)*2*(1-1/A(2).sqrt())*mean/A(p).sqrt()
        assert contrast>A(1)/24 and p//2*3>=p
        improved=((contrast-17*a)**2/2**30-3*a)/2
        assert improved>Q(1,2**44)
        for speed in (1,8,64,1024,65536):
            V=max(A(64),A(speed)/A(p).sqrt())
            rad=delta/V
            l=min(p,speed**2)
            assert rad>0 and rad<=delta/64 and 3*8192*rad**2*speed**2<l*Q(1,2**73)
            res.append(dict(genus=p,paired_seams=p//2,speed=speed,**pair('radius',rad,28),
                **pair('mean_before_gram',contrast,15),**pair('uniform_excess',l*Q(1,2**44),22),
                **pair('pair_excess',l*improved,22)))
    emit("seams",res)
    print(len(checks),"constant checks and",len(res),"instances")
if __name__=='__main__':
    ledger()
    rows()
