from pathlib import Path
import os,shutil,subprocess,sys
n='SDIRK9BilateralPureRanks';p=Path(__file__).resolve().parents[2]/'lean';w=Path(sys.argv[2]).resolve();f=Path('RKCert/ReviewedNative')/(n+'.lean');(w/f.parent).mkdir(parents=True,exist_ok=True);assert not (w/f).exists();shutil.copy(p/f,w/f)
s=(w/f).read_text();names=[l.split()[2]for l in s.splitlines()if l.startswith('public theorem ')];assert len(names)==5 and s.startswith('module\n')
def run(a):subprocess.run([sys.argv[1],*a],cwd=w,env={**os.environ,'LEAN_PATH':str(w)},check=True,timeout=30)
run(['--version']);run(['-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)]);q=w/'Consumer.lean';q.write_text('module\npublic import RKCert.ReviewedNative.'+n+'\n'+''.join('#print axioms RKCert.Portable.'+n+'.'+i+'\n'for i in names));run(['-j1','--root=.',q.name]);print('five independent public imports')
