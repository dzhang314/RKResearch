"""Regenerate both literal product certificates in temporary storage and compare bytes."""
from pathlib import Path
import sys,subprocess,tempfile
d=Path(__file__).resolve().parent;l=d.parents[1]/'lean/RKCert/ReviewedNative'
with tempfile.TemporaryDirectory()as where:
    t=Path(where)
    subprocess.run([sys.executable,'-B',str(d/'emit.py'),str(t)],check=True)
    names=sorted(t.glob('*.lean'));assert len(names)==2
    for src in names:assert src.read_bytes()==(l/src.name).read_bytes(),src
