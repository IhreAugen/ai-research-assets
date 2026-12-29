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
    os.chdir(BASE)
    for name in ("scalar.py","rational.py","witness.py","masses.py","markers.py","cuts.py",
                 "paths.py","rings.py","spectra.py","obstruction.py","audit.py"):
        print("Computing",name,flush=True)
        subprocess.run([sys.executable,"-B",name],check=True,cwd=BASE)
    print("All checks passed. Run figure.py for the illustrations.")

if __name__=="__main__":
    rerun()
