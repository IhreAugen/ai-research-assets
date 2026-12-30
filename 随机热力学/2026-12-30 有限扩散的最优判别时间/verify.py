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
    if sys.argv[1:]:
        raise SystemExit("Usage: python verify.py")
    os.chdir(BASE)
    for name in ("symbolic.py","thresholds.py"):
        print("Computing",name,flush=True)
        subprocess.run([sys.executable,"-B",name],check=True,cwd=BASE)
    from build import run_one
    run_one("grid.py","untimed.py","bounds.py","audit.py")
    print("All checks passed. Run figure.py for the illustrations.")

if __name__=="__main__":
    rerun()
