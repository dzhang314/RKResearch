import os,sys,subprocess,shutil
from pathlib import Path
n='SDIRK8LowReverseQuarticWeightIndependentEighth'
if __name__=='__main__':
 l=sys.argv[1];wd=Path(sys.argv[2]).resolve();p=Path('RKCert/ReviewedNative')/(n+'.lean');(wd/p.parent).mkdir(parents=True,exist_ok=True);shutil.copy(Path(__file__).resolve().parents[2]/'lean'/p,wd/p);env={**os.environ,'LEAN_PATH':str(wd)}
 names=[s.split()[1] for s in (wd/p).read_text().splitlines() if s.startswith('theorem ')];assert len(names)==8 and (wd/p).read_text().startswith('module\n')
 run=lambda c:subprocess.run([l,*c],cwd=wd,env=env,check=True);run(['--version']);run(['-j1','--root=.','-o',str(p.with_suffix('.olean')),str(p)]);f=wd/'Consumer.lean';f.write_text('module\npublic import RKCert.ReviewedNative.'+n+'\n'+''.join('#check RKCert.Portable.'+n+'.'+s+'\n' for s in names));run(['-j1','--root=.',f.name]);print('eight source-bound checks downstream imported',flush=True)
