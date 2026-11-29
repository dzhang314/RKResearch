"""Regenerate and kernel-compile the 1,304-line audit; no binary proof objects are inputs."""
from pathlib import Path
import subprocess,concurrent.futures,os,sys,argparse,time
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--lean',default='lean');p.add_argument('--jobs',type=int,default=2);a=p.parse_args()
out=a.output.resolve();out.mkdir(parents=True,exist_ok=True);root=Path(__file__).resolve().parent;s=root/'short'
for f in ['make_program.py','short_gen.py','finish_short.py']:subprocess.run([sys.executable,'-B',str(root/f)],check=True,cwd=root)
env=dict(os.environ,LEAN_PATH=str(out));lean=a.lean
def b(f):
 t=time.monotonic();vis=subprocess.run([lean,'-j1','-M1600','-o',str(out/(f.stem+'.olean')),str(f.name)],cwd=s,env=env,capture_output=True,text=True)
 if vis.stdout:print(vis.stdout.strip(),flush=True)
 if vis.stderr:print(vis.stderr.strip(),flush=True)
 vis.check_returncode()
 print(f.stem,round(time.monotonic()-t,2),flush=True)
def parallel(files):
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as ex:list(ex.map(b,files))
b(s/'ShortProgram.lean');parallel(sorted(s.glob('ShortData[0-9][0-9].lean')));b(s/'ShortData.lean');b(s/'ShortKernelBase.lean')
parallel(sorted(s.glob('ShortChecked*.lean'))+sorted(s.glob('ShortFinal*.lean')));b(s/'ShortTheorem.lean')
