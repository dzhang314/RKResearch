"""Recompute both physical-to-modular certificates and compare the complete generated Lean bytes."""
from pathlib import Path
import subprocess,sys,tempfile
d=Path(__file__).resolve().parent;l=d.parents[1]/'lean/RKCert/ReviewedNative'
with tempfile.TemporaryDirectory()as td:
    t=Path(td);subprocess.run([sys.executable,'-B',str(d/'fourth.py'),str(t)],check=True)
    fs=sorted(t.glob('*.lean'));assert len(fs)==2
    for f in fs:assert f.read_bytes()==(l/f.name).read_bytes(),f
