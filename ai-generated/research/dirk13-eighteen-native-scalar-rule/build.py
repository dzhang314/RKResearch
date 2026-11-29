"""Cold native scalar-rule replay, or reuse checked root/density modules."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

p=argparse.ArgumentParser()
p.add_argument('output',type=Path)
p.add_argument('--lean',default='lean')
p.add_argument('--density-cache',type=Path,
               help='one directory containing checked D13SelectedRoot and D13DensityNodal OLeans')
a=p.parse_args()
out=a.output.resolve()
out.mkdir(parents=True,exist_ok=True)
src=out/'src'
here=Path(__file__).resolve().parent
if a.density_cache:
    cache=a.density_cache.resolve()
    assert all((cache/(n+'.olean')).is_file() for n in
               ('D13SelectedRoot','D13DensityActual','D13DensityNodal'))
    deps=[cache]
else:
    base=out/'density'
    prev=here.parent/'dirk13-eighteen-native-density-moments'/'build.py'
    subprocess.run([sys.executable,'-B',str(prev),str(base),'--lean',a.lean],check=True)
    deps=[base,base/'selected'/'olean']
subprocess.run([sys.executable,'-B',str(here/'generate_geometry.py'),str(src)],check=True)
names=['D13DensityPrimitiveRange',*[f'D13DensityRange{j:02}' for j in range(13)],
       'D13DensityRawGuards','D13DensityFence']
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(out),*(str(x) for x in deps),env.get('LEAN_PATH','')])
for n in names:
    subprocess.run([a.lean,'-j1','-M4400','-o',str(out/(n+'.olean')),n+'.lean'],cwd=src,env=env,check=True)
subprocess.run([a.lean,'-j1','-M4400','-o',str(out/'D13DensitySites.olean'),'D13DensitySites.lean'],
               cwd=here,env=env,check=True)
