from pathlib import Path
import subprocess,sys,os,shutil
n='SDIRK8WidthTenSmallDiagonalPolynomial'
if __name__=='__main__':
 l=sys.argv[1];w=Path(sys.argv[2]).resolve();f=Path('RKCert/ReviewedNative')/(n+'.lean');(w/f.parent).mkdir(parents=True,exist_ok=True);shutil.copy(Path(__file__).resolve().parents[2]/'lean'/f,w/f)
 names=[s.split()[1].split('(')[0] for s in (w/f).read_text().splitlines() if s.startswith('theorem ')];assert len(names)==4 and (w/f).read_text().startswith('module\n')
 def run(a):subprocess.run([l,'-j1',*a],cwd=w,env={**os.environ,'LEAN_PATH':str(w)},check=True,timeout=30)
 run(['--version']);run(['--root=.','-o',str(f.with_suffix('.olean')),str(f)]);c=w/'User.lean';c.write_text('module\npublic import RKCert.ReviewedNative.'+n+'\n'+''.join('#check RKCert.Portable.'+n+'.'+s+'\n' for s in names));run(['--root=.',c.name]);print('both signed lifting theorems, remaining integer powers and interpolation margins imported')
