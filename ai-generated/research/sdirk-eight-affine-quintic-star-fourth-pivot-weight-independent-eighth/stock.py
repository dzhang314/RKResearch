from pathlib import Path
import sys,os,subprocess,shutil
NAME='SDIRK8AffineQuinticStarFourthPivotPositive'
if __name__=='__main__':
 lean=sys.argv[1];wd=Path(sys.argv[2]).resolve();p=Path('RKCert/ReviewedNative')/(NAME+'.lean');(wd/p.parent).mkdir(parents=True,exist_ok=True);shutil.copy(Path(__file__).resolve().parents[2]/'lean'/p,wd/p);env={**os.environ,'LEAN_PATH':str(wd)};ns='RKCert.Portable.'+NAME+'.';names=[x.split()[1] for x in (wd/p).read_text().splitlines() if x.startswith('theorem ')];assert len(names)==5
 run=lambda cmd:subprocess.run([lean,*cmd],cwd=wd,env=env,check=True);run(['--version']);run(['-j1','--root=.','-o',str(p.with_suffix('.olean')),str(p)]);f=wd/'Consumer.lean';f.write_text('module\npublic import RKCert.ReviewedNative.'+NAME+'\n'+''.join('#check '+ns+n+'\n' for n in names));run(['-j1','--root=.',f.name]);print('5 abstract ring and ordered-ring theorem names imported',flush=True)
