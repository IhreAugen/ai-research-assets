"""Build the native routines with no fast math and a process-private output."""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
from functools import lru_cache
import ctypes as ct
import numpy as np

fp=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
cp=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
C,D=ct.c_int,ct.c_double

def compile_solver(dst):
    cc=os.environ.get("COVER_CC") or shutil.which("cc") or shutil.which("zig")
    if cc:
        cmd=[cc]+(["cc"] if Path(cc).stem.lower()=="zig" else [])
    else:
        cmd=[sys.executable,"-m","ziglang","cc"]
    options=["-std=c11","-fno-fast-math","-ffp-contract=off","-O3","-shared"]
    if os.name!="nt":
        options+=["-fPIC"]
    src=Path(__file__).resolve().with_name("kernels.c")
    src2=src.with_name("lower.c")
    subprocess.run(cmd+options+[str(src),str(src2),"-o",str(dst)],check=True,cwd=dst.parent)

@lru_cache(None)
def load():
    lib=ct.CDLL(os.environ["MOVIE_KERNELS"])
    for name,args in [("smooth",[C]+[fp]*5+[C,D,D,fp]),
                      ("coarsen",[C,fp,fp]),("defect",[C]+7*[fp]),
                      ("refine",[C]+3*[fp]),("audit",[C]+11*[fp]),
                      ("lower",[C,C,C]+6*[fp]),
                      ("upper",[C,C,C,cp,fp,fp,fp,D,fp,fp])]:
        f=getattr(lib,name)
        f.argtypes=args
        f.restype=D if name=="smooth" else None
    return lib

def run_one(*names):
    with tempfile.TemporaryDirectory(prefix="stopping-") as tmp:
        lib=Path(tmp).resolve()/("solver.dll" if os.name=="nt" else "solver.so")
        compile_solver(lib)
        env=dict(os.environ,MOVIE_KERNELS=str(lib),PYTHONDONTWRITEBYTECODE="1")
        for name in names:
            print("Running",name,flush=True)
            subprocess.run([sys.executable,"-B",name],check=True,env=env)
