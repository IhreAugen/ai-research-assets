"""Mutation tests against the exported numbers. Only in-memory copies change."""
from copy import deepcopy
import json
from recheck import table,read,read_spec,direct,interval
from segments import bounds
from convolution import law
from flint import ctx
ctx.prec=448

def get(p):
    with open(p+'.json',encoding='utf8') as f:
        return json.load(f)

def main():
    negative=[]
    def reject(why,func,*args):
        try:
            func(*args)
        except AssertionError:
            negative.append(why)
            return
        raise AssertionError('corruption not detected: '+why)
    i=next(z for z in read('designs') if z['model']=='four')
    cand=next(z for z in read('challenge') if z['model']=='variable4')
    assert read_spec(i) and read_spec(cand)
    for d,k,v in [(i,'z',['0','1/2']),(i,'shift',['0','0']),(i,'scale','2'),
                  (i,'eta',['0','0']),(cand,'scale','1'),(cand,'alpha',['1','1']),
                  (cand,'parameters',cand['parameters'].replace('1.022414','1.04'))]:
        obj=deepcopy(d)
        obj[k]=v
        reject(obj['model']+' '+k,read_spec,obj)
    for k,v in [('src',1),('level',2),('k_forward',['1','1']),('k_reverse',['0','0'])]:
        obj=deepcopy(cand)
        obj['rates'][0][k]=v
        reject(k,read_spec,obj)
    for field in ['mass','half_scores']:
        obj=deepcopy(i)
        obj[field][1]=['0','0']
        reject(field,read_spec,obj)
    rows=[u for u in table('counts') if (u['x'],u['model'])==(i['x'],i['model'])]
    vals=next(u for u in table('movies') if (u['x'],u['model'])==(i['x'],i['model']))
    direct(i,rows,vals)
    for k,v in [('groups','0'),('conditional_hi','0')]:
        data=deepcopy(rows)
        data[-1][k]=v
        reject(k,direct,i,data,vals)
    reject('missing last row',direct,i,rows[:-1],vals)
    reject('tail',direct,dict(i,tail_upper='0'),rows,vals)
    reject('error percent',direct,i,rows,dict(vals,error_percent_lo='50'))
    lattice=table('lattice')
    law(lattice)
    sample=deepcopy(lattice)
    sample[800]['raw']='0'
    reject('signed trial mass',law,sample)
    sample=deepcopy(lattice)
    sample[0]['index']='1'
    reject('lattice index',law,sample)
    p=get('projection')
    cv=get('convolution')
    E=[interval(v) for v in get('segments')['halfline']]
    rows=table('penalty')
    # Use the independent law to reconstruct the coefficient at full precision.
    T,w,m=law(lattice)
    A=1+sum(q/t.cosh() for q,t in zip(w,T))
    assert bounds(E,A,p,rows,cv)
    reject('local multiplier',bounds,E,A,dict(p,factor=['0','0.001']),rows,cv)
    fake=deepcopy(rows)
    fake[4]['error_percent_lower']='5.45'
    reject('inflated finite lower bound',bounds,E,A,p,fake,cv)
    reject('swapped continuum endpoints',bounds,E,A,p,rows,dict(cv,tangent_floor=cv['overlap']))
    with open('audit.json','w',encoding='utf8',newline='\n') as f:
        json.dump(dict(rejected=negative,count=len(negative)),f,indent=1)
        f.write('\n')
    print('Rejected',len(negative),'specified corruptions after positive controls')
if __name__=='__main__':
    main()
