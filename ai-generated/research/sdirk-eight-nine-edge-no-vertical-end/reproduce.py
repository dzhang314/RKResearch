from pathlib import Path
import subprocess,tempfile,sys
p=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as dd:
 d=Path(dd)
 for s in ['encode','link','original','compare']:
  subprocess.run([sys.executable,'-B',str(p/(s+'.py')),str(d)],check=True)
 fs=sorted(d.glob('*.lean'));assert len(fs)==124,len(fs)
 for f in fs:assert f.read_bytes()==(p.parents[1]/'lean/RKCert/ReviewedNative'/f.name).read_bytes(),f.name
 for j in (1,2):assert (d/f'phase{j}.json').read_bytes()==(p/f'phase{j}.json').read_bytes()
 print('all 124 generated Lean sources and both independent inverse matrices match byte for byte')
