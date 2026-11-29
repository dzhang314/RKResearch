"""Rebuild the pinned real theorem against a fresh numeric-trace build and the pinned Mathlib environment."""
from pathlib import Path
import subprocess,os,sys,argparse
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('short',type=Path,help='output of sibling kernel-root-audit/build.py');p.add_argument('--lean',default='lean');a=p.parse_args()
root=Path(__file__).resolve().parent;o=a.output.resolve();o.mkdir(exist_ok=True,parents=True)
assert (a.short/'ShortTheorem.olean').exists()
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(o),str(a.short.resolve()),os.environ.get('LEAN_PATH','')]))
for n in ['BanachRoot','IntervalSound','JetSound','Evaluation','Precondition','MatrixSound','RealRoot']:
 subprocess.run([a.lean,'-j1','-o',str(o/(n+'.olean')),n+'.lean'],cwd=root,env=env,check=True)
