"""Group the 63 by 63 Fourier square by squared frequency."""
from functools import lru_cache
from flint import arb,ctx
from enclosures import as_ball
import numpy as np

@lru_cache(None)
def modes(prec):
    ctx.prec=prec
    d={}
    for i in range(32):
        for j in range(32):
            q=i*i+j*j
            if not q:
                continue
            a=49*(32-i)**2*(32-j)**2*(1+int(i>0))*(1+int(j>0))
            d[q]=d.get(q,0)+a
    assert sum(d.values())==23355171840
    return [(2*arb.pi()**2*k,arb(v)/2**26) for k,v in sorted(d.items())]

def down(v):
    a=float(v)
    if not as_ball(a)<=v:
        a=float(np.nextafter(a,-np.inf))
    assert as_ball(a)<=v
    return a

def up(v):
    return -down(-v)
