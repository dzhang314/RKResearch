"""Regenerate and compare all 38 source modules for the two exact nodal certificates."""
from pathlib import Path
import subprocess,sys,tempfile
d=Path(__file__).resolve().parent;l=d.parents[1]/'lean/RKCert/ReviewedNative'
with tempfile.TemporaryDirectory()as td:
 t=Path(td)
 for prog in ('generate.py','blocks.py'):
  subprocess.run([sys.executable,'-B',str(d/prog),str(t)],check=True)
 files=sorted(t.glob('*.lean'));assert len(files)==38
 for f in files:assert f.read_bytes()==(l/f.name).read_bytes(),f.name
 print('all',len(files),'generated Lean source files match byte-for-byte')
