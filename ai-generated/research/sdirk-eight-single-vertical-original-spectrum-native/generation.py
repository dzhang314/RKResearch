"""Regenerate in temporary storage, checking all generated sources against the checkout."""
import sys,subprocess,tempfile,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[2]
r=repo/'ai-generated'/'research';L=here.parents[1]/'lean'/'RKCert'/'ReviewedNative'
with tempfile.TemporaryDirectory()as t:
 t=Path(t)
 a=subprocess.run([sys.executable,'-B',str(here/'cells.py'),str(r/'sdirk-eight-nine-chain-one-sided-clock-eliminants-native'),str(r/'sdirk-eight-nine-chain-single-vertical-unique-parameters'),str(t)],check=True,stdout=subprocess.DEVNULL)
 subprocess.run([sys.executable,'-B',str(here/'gates.py'),str(t)],check=True)
 files=sorted(t.glob('*.lean'));assert len(files)==36
 for f in files:assert (L/f.name).read_bytes()==f.read_bytes(),f.name
 H=hashlib.sha256(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+' '+f.name+'\n'for f in files).encode()).hexdigest()
 print('2 phases; 2 original orientations; 3 matrices with 4 entries; affine fourth mark retained.')
 print('All 48 signed/ordinary native reads and all 6 projection identities regenerated.')
 print('Generated module count:',len(files),'; source set SHA256:',H)
