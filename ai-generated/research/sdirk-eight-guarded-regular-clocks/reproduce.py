"""Regenerate the original pencil and regular-clock certificates end to end."""
from pathlib import Path
import tempfile,subprocess,sys
p=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
 t=Path(d)
 for name in ('pencils','clocks','end'):
  subprocess.run([sys.executable,'-B',str(p/(name+'.py')),str(t)],check=True)
 out=sorted(t.glob('*.lean'));assert len(out)==23,len(out)
 for f in out:assert f.read_bytes()==(p.parents[1]/'lean/RKCert/ReviewedNative'/f.name).read_bytes(),f.name
 print('all 23 generated pencil, regular-clock and original-tableau sources match byte for byte')
