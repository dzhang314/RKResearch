from pathlib import Path
import subprocess,sys,os,shutil
n='SDIRK8OneFrontCoprimeArithmeticHeadsArithmeticRear'
if __name__=='__main__':
 l=sys.argv[1];w=Path(sys.argv[2]).resolve();f=Path('RKCert/ReviewedNative')/(n+'.lean');(w/f.parent).mkdir(parents=True,exist_ok=True);shutil.copy(Path(__file__).resolve().parents[2]/'lean'/f,w/f)
 names=[s.split()[1] for s in (w/f).read_text().splitlines() if s.startswith('theorem ')];assert len(names)>=20 and (w/f).read_text().startswith('module\n')
 run=lambda a:subprocess.run([l,*a],cwd=w,env={**os.environ,'LEAN_PATH':str(w)},check=True);run(['--version']);run(['-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)]);c=w/'Consumer.lean';c.write_text('module\npublic import RKCert.ReviewedNative.'+n+'\n'+''.join('#check RKCert.Portable.'+n+'.'+s+'\n' for s in names));run(['-j1','--root=.',c.name]);print(len(names),'complete arithmetic-head arithmetic-rear height/Bezout receipts publicly imported',flush=True)
