"""Cover the large-period end and the near-separating strip without any phases."""
from tables import Ball as A,Q,record,emit,ctx
from coeff import modes
from itertools import product
from collections import Counter
P=2*A.pi()
u=5/P**2
K=3*A(2).log()/4+A(2)**(-24)
Z=A(3).zeta()
N=3
weights=list(modes(N))
pi=A.pi()

def far(b):
    a,v,c,A1,V,C=(A(x) for x in b)
    dl=(a*v-C*C).max(A(9)/16)
    dh=A1*V-c*c
    # (a-c)(b-c)/(ab-c^2) increases in a and b and decreases in c.
    upper=(A1-c)*(V-c)/(A1*V-c*c)
    p=P/12*(a+v-C-5*C*upper)-K
    if p>A('1.026'): return True
    q=(-P*C).exp()
    alt=sum((-1)**(n+1)*(1+n*P*C)*q**n/n**3 for n in range(1,13))
    p+=u*(Z+alt)/dh-(1+(-P*c).exp()).log()
    if p>A('.331'): return True
    for i,j,k,m,w in weights:
        small=pi*A(3).sqrt()*(i+j+min(Q(k,2),0))
        low=(P*(i*a+j*v+k*(c if k>=0 else C))).max(small)
        high=P*(i*A1+j*V+k*(C if k>=0 else c))
        H=abs(m+u*(1+low)/dh).max(abs(m+u*(1+high)/dl))
        p-=abs(w)*(-low).exp()*H
        if p<0:return False
    return p>A('.001581')

def cover(box,depth,ledger):
    a,v,c,A1,V,C=box
    A1=min(A1,V);C=min(C,A1/2)
    a=max(a,2*c);v=max(v,a)
    if a>A1 or v>V or c>C:
        ledger['empty']+=1;return
    box=[a,v,c,A1,V,C]
    if far(box):
        ledger['closed']+=1
        ledger['depth']=max(ledger['depth'],depth)
        return
    assert depth<66,box
    j=max(range(3),key=lambda j:(box[j+3]-box[j])*(1,1,2)[j])
    cut=(box[j]+box[j+3])/2
    low,high=box[:],box[:]
    low[j+3]=cut;high[j]=cut
    cover(low,depth+1,ledger)
    cover(high,depth+1,ledger)

def main():
    ctx.prec=144
    assert 2*pi*7/27-A(2).log()-A('.331')-K>0
    assert (1+(-A('2.73')).exp())**2*A('3.73')<9*pi*pi/20
    out=[]
    for region,box in (('large',(Q(866,1000),Q(3,2),Q(0),Q(7),Q(7),Q(7,2))),
                  ('thin',(Q(866,1000),Q(866,1000),Q(0),Q(3,2),Q(3,2),Q(1,8)))):
        ledger=Counter()
        cover(box,0,ledger)
        out.append({'region':region,'closed':ledger['closed'],'discarded':ledger['empty'],
                   'max_depth':ledger['depth'],'root':','.join(map(str,box))})
        print(out[-1],flush=True)
    emit('outer',out)
if __name__=='__main__':main()
