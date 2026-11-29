"""Cold stock plus pinned real replay. Provide the Mathlib LEAN_PATH."""
from pathlib import Path
import os
import sys
import argparse
import subprocess
import time

p=argparse.ArgumentParser()
p.add_argument('output',type=Path)
p.add_argument('--lean',default='lean')
p.add_argument('--reuse-stock',action='store_true',
               help='the exact cold stock build has already populated output/olean')
a=p.parse_args()
out=a.output.resolve()
src=out/'src'
dst=out/'olean'
here=Path(__file__).resolve().parent
stock=here.parent/'dirk13-eighteen-native-rational-root'
if a.reuse_stock:
    assert (dst/'D13ShortTheorem.olean').is_file()
    assert (dst/'D13Precondition.olean').is_file()
else:
    subprocess.run([sys.executable,'-B',str(stock/'build.py'),str(out),'--lean',a.lean],check=True)
subprocess.run([sys.executable,'-B',str(here/'generate.py'),str(src)],check=True)
env=dict(os.environ)
p0=env.get('LEAN_PATH')
env['LEAN_PATH']=str(dst)+(os.pathsep+p0 if p0 else '')
names=['D13BanachRoot','D13IntervalSound','D13JetSound','D13Evaluation',
       'D13MatrixSound','D13RealRoot','D13ValueStep']
names += [f.stem for f in sorted(src.glob('D13Literal[0-9][0-9].lean'))]
names += ['D13SelectedRoot']
for n in names:
    t=time.monotonic()
    subprocess.run([a.lean,'-j1','-M4400','-o',str(dst/(n+'.olean')),n+'.lean'],
                   cwd=src,env=env,check=True)
    print(n,round(time.monotonic()-t,2),flush=True)
