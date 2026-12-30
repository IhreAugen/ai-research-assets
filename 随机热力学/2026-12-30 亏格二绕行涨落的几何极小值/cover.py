"""Compile cover.c in a temporary directory. Deterministic, single worker."""
from tables import BASE,record,emit
import sys,os,subprocess as sp,csv,io,shutil,tempfile
from pathlib import Path
from coeff import gen
def compile_cover(tmp):
    selected=os.environ.get('COVER_CC')
    name=selected or shutil.which('cc') or shutil.which('clang') or shutil.which('gcc') or shutil.which('zig')
    assert name, "Set COVER_CC to a C11 compiler or the zig executable"
    exe=tmp/('cover.exe' if os.name=='nt' else 'cover')
    args=[name]
    if Path(name).stem.lower()=='zig':args+=['cc']
    args+=['-std=c11','-O3','-UNDEBUG','-ffp-contract=off','-fno-fast-math','-g0',
           'cover.c','-o',str(exe),'-lm']
    shutil.copyfile(BASE/'cover.c',tmp/'cover.c')
    sp.run(args,cwd=tmp,check=True)
    return exe

def main():
    assert __debug__
    with tempfile.TemporaryDirectory(prefix='genus-') as here:
        tmp=Path(here).resolve()
        gen(tmp/'modes.txt')
        code=compile_cover(tmp)
        x=sp.run([str(code)],cwd=tmp,stdout=sp.PIPE,check=True,text=True)
        rows=list(csv.DictReader(io.StringIO(x.stdout)))
        headers=['depth','empty','reduction','local','value','taylor','phase']
        assert rows and list(rows[0])==headers
        counts=dict.fromkeys(headers[1:],0)
        live=1
        for level,row in enumerate(rows):
            assert int(row['depth'])==level and live>0
            for key in counts:
                n=int(row[key])
                assert n>=0
                live-=n
                counts[key]+=n
            assert live>=0
            live*=2
        assert not live and counts['local']>0 and counts['reduction']>0
        examples=[]
        for line in (tmp/'examples.txt').read_text(encoding='ascii').splitlines():
            w=line.split()
            assert len(w)==29
            info=dict(zip(('order','rule','index','count'),map(int,w[:4])))
            for k,j in zip(['margin']+[s+d for d in "abcxyt" for s in ('lo_','hi_','center_','rad_')],w[4:]):
                info[k]=float.fromhex(j).hex()
            examples.append(info)
        for j,k in enumerate(headers[-3:],1):
            assert sum(x['count'] for x in examples if x['rule']==j)==counts[k]
        emit("examples",examples)
        emit("cover",rows)
        record("closure",{'nodes':2*sum(counts.values())-1,'leaves':sum(counts.values()),
           'by_rule':counts,'max_depth':len(rows)-1,'unresolved':live,
           'partition':'midpoint binary recursion with clipping by 0 <= 2c <= a <= b'})
if __name__=='__main__':
    main()
