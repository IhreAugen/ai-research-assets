"""Regenerate the tabular evidence of the manuscript from source alone."""
import os
import subprocess
import sys
from pathlib import Path
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
os.environ["PYTHONDONTWRITEBYTECODE"]="1"
os.environ["CUDA_VISIBLE_DEVICES"]="-1"
BASE=Path(__file__).resolve().parent

def rerun():
    if not __debug__:
        raise RuntimeError("Run without -O. Numerical acceptance uses assertions.")
    if sys.argv[1:] not in ([],["--local"]):
        raise SystemExit("Usage: python verify.py [--local]")
    os.chdir(BASE)
    for name in ("bolza.py","quotients.py","boxes.py","hessian.py","period.py","outer.py","center.py","stability.py","slice.py","cover.py","recheck.py","audit.py"):
        if name=="cover.py" and sys.argv[1:]==["--local"]:
            print("Partial check only. Global search and final audit omitted.")
            return
        print("Computing",name,flush=True)
        subprocess.run([sys.executable,"-B",name],check=True,cwd=BASE)
    print("All checks passed. Run figure.py for the illustrations.")

if __name__=="__main__":
    rerun()
