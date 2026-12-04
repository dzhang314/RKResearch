from pathlib import Path
import subprocess,tempfile,sys
p=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
 t=Path(d)
 for script in ('rows','early','original','compare'):
  subprocess.run([sys.executable,'-B',str(p/(script+'.py')),str(t)],check=True)
 out=sorted(t.glob('*.lean'));assert len(out)==30,len(out)
 for f in out:assert f.read_bytes()==(p.parents[1]/'lean/RKCert/ReviewedNative'/f.name).read_bytes(),f.name
 print('all 30 generated Lean sources match byte for byte')
