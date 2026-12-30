"""Extra finite-time witness, independent of the original limiting thresholds."""
from tails import exact,ctx,run,save

def early():
    ctx.prec=202;ctx.cap=9
    ys=[exact(v) for v in ('.18','.29','.39')]
    data=run(120,ys,16)
    assert all(exact(row[2])>0 for row in data[0])
    save(data,"early_")
if __name__=='__main__':
    early()
