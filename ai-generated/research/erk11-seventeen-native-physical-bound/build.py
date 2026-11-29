"""Build the native strict physical tableau and next-order failure; no prebuilt theorem is shipped."""
from pathlib import Path
import argparse,os,subprocess,tarfile,tempfile,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('short',type=Path,help='sibling kernel-root-audit output');p.add_argument('realroot',type=Path,help='sibling native-real-root output');p.add_argument('--lean',default='lean');p.add_argument('--jobs',type=int,default=2);a=p.parse_args()
r=Path(__file__).resolve().parent;o=a.output.resolve();o.mkdir(parents=True,exist_ok=True)
assert (a.short/'ShortTheorem.olean').exists() and (a.realroot/'RealRoot.olean').exists()
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(o),str(a.realroot.resolve()),str(a.short.resolve()),os.environ.get('LEAN_PATH','')]))
def build(f):
 subprocess.run([a.lean,'-j1','-M2200','-o',str(o/(f.stem+'.olean')),f.name],cwd=f.parent,env=env,check=True)
def par(xs):
 with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,a.jobs)) as e:list(e.map(build,xs))
with tempfile.TemporaryDirectory(prefix='rk17phys-')as t:
 d=Path(t)
 with tarfile.open(r/'checked-physical-source.tar.gz') as z:
  assert all(i.isfile() and i.name==Path(i.name).name and i.name.endswith('.lean')for i in z);z.extractall(d,filter='data')
 build(d/'PhysicalProgram.lean');par(sorted(d.glob('PhData*.lean'))+[d/'BindData.lean']);build(d/'PhGuardBase.lean')
 par(sorted(d.glob('PhChecked*.lean'))+sorted(d.glob('BindRow*.lean')))
 build(d/'BindGraph.lean');build(d/'PhAll.lean')
 for name in ['Sharper','Material','Tableau']:build(r/(name+'.lean'))
