"""Reproducibly kernel-compile all stock root circuit certificates."""
from pathlib import Path
import sys, os, subprocess, argparse, time
p=argparse.ArgumentParser()
p.add_argument('output',type=Path);p.add_argument('--lean',default='lean')
p.add_argument('--resume',action='store_true',help='reuse compiled outputs in this build dir')
a=p.parse_args()
root=Path(__file__).resolve().parent
out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
src=out/'src';dst=out/'olean';dst.mkdir(exist_ok=True)
if not a.resume or not src.exists():
    subprocess.run([sys.executable,'-B',str(root/'generate.py'),str(src)],check=True)
env=dict(os.environ)
env['LEAN_PATH']=str(dst)
def check(n):
    f=dst/(n+'.olean')
    if a.resume and f.exists(): return
    t=time.monotonic()
    q=subprocess.run([a.lean,'-j1','-M1600','-o',str(f),n+'.lean'],cwd=src,env=env,
        check=False,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if q.stdout: print(q.stdout.strip(),flush=True)
    q.check_returncode()
    print(n,round(time.monotonic()-t,2),flush=True)
def groups(globs):
    for pat in globs:
        for path in sorted(src.glob(pat+'.lean')): check(path.stem)
groups(['D13ShortProgram','D13ShortData[0-9][0-9]','D13ShortData','D13ShortKernelBase',
    'D13ShortChecked*','D13ShortFinal*','D13ShortTheorem','D13Precondition'])
