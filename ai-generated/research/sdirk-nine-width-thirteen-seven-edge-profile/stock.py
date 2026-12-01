from pathlib import Path
import sys,os,shutil,subprocess
name='SDIRK9SevenEdgeProfile';home=Path(__file__).resolve().parent
def go():
 exe=sys.argv[1];w=Path(sys.argv[2]).resolve();f=Path('RKCert/ReviewedNative')/(name+'.lean');(w/f.parent).mkdir(parents=True,exist_ok=True);assert not (w/f).exists()
 shutil.copy(home.parents[1]/'lean'/f,w/f);s=(w/f).read_text();names=[line.split()[1]for line in s.splitlines()if line.startswith('theorem ')];assert len(names)==28 and s.startswith('module\n')
 run=lambda args:subprocess.run([exe,*args],cwd=w,env={**os.environ,'LEAN_PATH':str(w)},timeout=30,check=True)
 run(['--version']);run(['-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)])
 q=w/'Consumer.lean';q.write_text('module\npublic import RKCert.ReviewedNative.'+name+'\n'+''.join('#print axioms RKCert.Portable.'+name+'.'+n+'\n' for n in names))
 run(['-j1','--root=.',q.name]);print(len(names),'public imports checked independently',flush=True)
if __name__=='__main__':go()
