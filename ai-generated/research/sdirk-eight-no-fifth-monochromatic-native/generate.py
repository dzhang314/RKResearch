"""Rebuild the 49 literal local-rule, chamber and incidence modules in a
temporary directory. No source or proof artifact is written to the checkout."""
import argparse,hashlib,os,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[3])
p.add_argument('--sources',type=Path,default=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative')
a=p.parse_args()
r=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as t:
    env={**os.environ,'RK_GENERATOR_TARGET':t,'RK_GENERATOR_REPO':str(a.repo.resolve())}
    subprocess.run([sys.executable,'-B',str(r/'emit_physical_dispatch.py')],env=env,check=True)
    fs=sorted(Path(t).glob('*.lean'));assert len(fs)==49
    for f in fs:assert f.read_bytes()==(a.sources/f.name).read_bytes(),f.name
    dig=hashlib.sha256(''.join(hashlib.sha256(x.read_bytes()).hexdigest()+'  '+x.name+'\n'for x in fs).encode()).hexdigest()
    print('regenerated',len(fs),'native literal sources byte-for-byte; ordered inventory',dig)
