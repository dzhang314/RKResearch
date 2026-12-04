"""Regenerate both branch certificates and compare every source byte."""
from pathlib import Path
import tempfile,subprocess,sys
p=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp)
 subprocess.run([sys.executable,'-B',str(p/'ratio.py'),str(t)],check=True)
 out=sorted(t.glob('*.lean'))
 assert len(out)==2
 for f in out:assert f.read_bytes()==(p.parents[1]/'lean/RKCert/ReviewedNative'/f.name).read_bytes(),f.name
 print('both generated Lean sources match byte for byte')
