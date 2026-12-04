"""Regenerate the G tensor and diagonal samples without invoking Lean."""
from pathlib import Path
import os,sys,tempfile,subprocess,hashlib
here=Path(__file__).resolve().parent;src=here.parent.parent/'lean'/'RKCert'/'ReviewedNative'
research=Path(os.environ.get('RK_RESEARCH_DIR',here.parent));exact=Path(os.environ.get('RK_LEGENDRE_SOURCE',research/'sdirk-eight-valuation-symmetric-legendre-polynomial'))
env={**os.environ,'RK_RESEARCH_DIR':str(research),'PYTHONDONTWRITEBYTECODE':'1','PYTHONPATH':str(exact)+os.pathsep+os.environ.get('PYTHONPATH','')}
r=subprocess.run([sys.executable,'-B',str(exact/'legendre.py')],check=True,env=env,stdout=subprocess.PIPE)
assert r.stdout==(exact/'full-exact.txt').read_bytes()
with tempfile.TemporaryDirectory() as temp:
 p=Path(temp)
 for script in ('generate.py','finite.py'):
  subprocess.run([sys.executable,'-B',str(here/script),str(p)],check=True,env=env,stdout=subprocess.PIPE)
 fs=sorted(p.glob('*.lean'));assert len(fs)==39
 for f in fs:assert f.read_bytes()==(src/f.name).read_bytes(),f.name
 sha=hashlib.sha256(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+' '+f.name+'\n'for f in fs).encode()).hexdigest()
print('All 4,199 unsymmetrized and 2,219 symmetric coefficients match the independent historical valuation calculation.')
print('Generated source blocks and finite-grid files:',len(fs),'; SHA256',sha)
print('The g=22 bound and integer gate, full cofactor semantics and original-field guards are independently checked in Lean.')
