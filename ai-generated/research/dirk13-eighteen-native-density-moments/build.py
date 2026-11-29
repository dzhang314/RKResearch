"""Check the three native density and cardinal modules in pinned Mathlib."""
from pathlib import Path
import argparse
import os
import subprocess
import sys

p=argparse.ArgumentParser()
p.add_argument('output',type=Path)
p.add_argument('--lean',default='lean')
p.add_argument('--root-cache',type=Path,help='optional already rechecked selected-root OLEAN directory')
a=p.parse_args()
here=Path(__file__).resolve().parent
out=a.output.resolve()
out.mkdir(parents=True,exist_ok=True)
if a.root_cache:
    root=a.root_cache.resolve()
    assert (root/'D13SelectedRoot.olean').is_file()
else:
    root=out/'selected'
    subprocess.run([sys.executable,'-B',str(here.parent/'dirk13-eighteen-native-selected-root'/'build.py'),
                    str(root),'--lean',a.lean],check=True)
    root=root/'olean'
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(out),str(root),env.get('LEAN_PATH','')])
for n in ('Algebra','Actual','Nodal'):
    module='D13Density'+n
    subprocess.run([a.lean,'-j1','-M4400','-o',str(out/(module+'.olean')),module+'.lean'],
                   cwd=here,env=env,check=True)
