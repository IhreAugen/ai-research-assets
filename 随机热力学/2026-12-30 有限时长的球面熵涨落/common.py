"""Common interval arithmetic and reproducible CSV format."""
from pathlib import Path
import csv
from flint import arb,acb,ctx,fmpq
from fractions import Fraction as Q

BASE=Path(__file__).resolve().parent
def emit(name,fields,rows):
    rows=list(rows)
    assert len(rows)>0 and all(len(r)==len(fields) for r in rows)
    with (BASE/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(fields)
        w.writerows(rows)
    print(name,len(rows),flush=True)

def read(name):
    with (BASE/(name+'.csv')).open('r',encoding='utf8') as f:
        return list(csv.DictReader(f))

def exact(v):
    f=Q(v)
    return arb(fmpq(f.numerator,f.denominator))

def interval(lo,hi):
    return exact(lo).union(exact(hi))

def down(x,n=25):
    return int((x*10**n).lower().floor().unique_fmpz())

def up(x,n=25):
    return int((x*10**n).upper().ceil().unique_fmpz())

def decimal(i,n):
    m,r=divmod(abs(i),10**n)
    return ('-' if i<0 else '')+str(m)+'.'+str(r).zfill(n)

def fmt(x,n=25):
    return [decimal(j,n) for j in [down(x,n),up(x,n)]]

def ub(x,n=25):
    return decimal(up(x,n),n)

def radius(x):
    return arb(0,x.abs_upper())

def disc(x):
    b=radius(x)
    return acb(b,b)
