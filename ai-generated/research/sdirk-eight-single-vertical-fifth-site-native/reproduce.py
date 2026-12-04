"""Regenerate and compare all eight split full-fibre proof modules."""
from pathlib import Path
import subprocess,sys,tempfile
d=Path(__file__).resolve().parent;l=d.parents[1]/'lean/RKCert/ReviewedNative'
with tempfile.TemporaryDirectory()as td:
    t=Path(td)
    for p in ('fifth.py','split.py'):
        subprocess.run([sys.executable,'-B',str(d/p),str(t)],check=True)
    files=sorted(t.glob('*.lean'));assert len(files)==8
    for f in files:assert f.read_bytes()==(l/f.name).read_bytes(),f
