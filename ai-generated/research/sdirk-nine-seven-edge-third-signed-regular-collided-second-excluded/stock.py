from pathlib import Path
import os,subprocess,sys,shutil
n='SDIRK9ThirdSignedRegularSecondCollision';w=Path(sys.argv[2]).resolve();f=Path('RKCert/ReviewedNative')/(n+'.lean');(w/f.parent).mkdir(parents=True,exist_ok=True);assert not (w/f).exists();shutil.copy(Path(__file__).resolve().parents[2]/'lean'/f,w/f)
s=(w/f).read_text();names=[l.split()[1]for l in s.splitlines()if l.startswith('theorem ')];assert len(names)==24 and s.startswith('module\n')
def run(a):subprocess.run([sys.argv[1],*a],cwd=w,env={**os.environ,'LEAN_PATH':str(w)},timeout=30,check=True)
run(['--version']);run(['-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)]);q=w/'Consumer.lean';q.write_text('module\npublic import RKCert.ReviewedNative.'+n+'\n'+''.join('#print axioms RKCert.Portable.'+n+'.'+j+'\n'for j in names));run(['-j1','--root=.',q.name]);print('24 independent public imports')
