"""Shared, deterministic file and interval conventions. No stochastic inputs."""
from flint import fmpq as Q, arb as Ball, ctx
from pathlib import Path
import csv
import json
ctx.prec=896
BASE=Path(__file__).resolve().parent

def emit(name,rows):
    assert rows and all(list(r)==list(rows[0]) for r in rows)
    with (BASE/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
def record(name,data):
    (BASE/(name+'.json')).write_text(json.dumps(data,indent=2,ensure_ascii=False,
        allow_nan=False,sort_keys=True)+'\n',encoding='utf8',newline='\n')
def grid(x,p=12):
    """Integer endpoints in units 10^-p. Round both ways, rejecting wide balls."""
    scaled=Ball(x)*10**p
    lo=int(scaled.lower().floor().unique_fmpz())
    hi=int(scaled.upper().ceil().unique_fmpz())
    assert hi-lo<=2
    return lo,hi
def decimal(z,p=12):
    return ('-' if z<0 else '')+str(abs(z)//10**p)+'.'+str(abs(z)%10**p).zfill(p)
def pair(name,val,p=12):
    lo,hi=grid(val,p)
    return {name+'_lo':decimal(lo,p),name+'_hi':decimal(hi,p)}
def fmt(x):
    return decimal(grid(x,15)[0],15)

def sandwich(name,lower,upper,p=12):
    lo=grid(lower,p)[0]
    hi=grid(upper,p)[1]
    assert 0<=hi-lo<=2, (name,lo,hi)
    return {name+'_lo':decimal(lo,p),name+'_hi':decimal(hi,p)}
