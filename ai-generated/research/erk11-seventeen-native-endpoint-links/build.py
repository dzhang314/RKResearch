"""Rebuild from Lean source against the previous three pinned native packets."""
from pathlib import Path
import os,argparse,subprocess,tarfile,tempfile,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('physical',type=Path);p.add_argument('realroot',type=Path);p.add_argument('short',type=Path);p.add_argument('--lean',default='lean');p.add_argument('--jobs',type=int,default=2);a=p.parse_args()
root=Path(__file__).resolve().parent;o=a.output.resolve();o.mkdir(parents=True,exist_ok=True)
for d,n in [(a.physical,'Tableau'),(a.realroot,'RealRoot'),(a.short,'ShortTheorem')]:assert (d/(n+'.olean')).is_file()
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(o),str(a.physical.resolve()),str(a.realroot.resolve()),str(a.short.resolve()),os.environ.get('LEAN_PATH','')]))
def build(x):subprocess.run([a.lean,'-j1','-M2300','-o',str(o/(x.stem+'.olean')),x.name],cwd=x.parent,env=env,check=True)
def par(fs):
 with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,a.jobs))as e:list(e.map(build,fs))
with tempfile.TemporaryDirectory(prefix='rk17links-')as t:
 d=Path(t)
 with tarfile.open(root/'generated-lean-source.tar.gz')as z:
  assert all(i.isfile()and i.name==Path(i.name).name and i.name.endswith('.lean')for i in z);z.extractall(d,filter='data')
 build(d/'AdjData.lean');par(sorted(d.glob('AdjColumn*.lean'))+[d/'RefHints.lean'])
 par([d/'AdjGraph.lean',root/'RefCore.lean']);par([root/'Adjoint.lean',root/'CardCode.lean'])
 par([root/'RefSound.lean',root/'CardLiteral.lean']);par(sorted(d.glob('CardRef*.lean'))+[root/'CardSemantic.lean',root/'CardLaws.lean'])
 for n in ['CardGraph','CardPayout','PhysicalEndpoint']:build(root/(n+'.lean'))
