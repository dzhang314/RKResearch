"""Rebuild the exact native project DAG; third-party pinned Mathlib/packages are prebuilt."""
import argparse,hashlib,os,re,shutil,subprocess,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent; R=P.parents[2]; S=R/'ai-generated/lean'
END='RKCert.ReviewedNative.SDIRK8ActiveDepthSevenNative'; GEN='RKCert.ReviewedNative.ScalarWordMoments'
pat=re.compile(r'^\s*(?:(?:public|private)\s+)?import\s+((?:RKCert|RKResearch)(?:\.[A-Za-z_0-9]+)*)\b',re.M)
def path(m):return (S if m.startswith('RKCert') else R)/Path(m.replace('.','/')+'.lean')
def topo():
 seen=set(); out=[]
 def walk(n):
  if n in seen:return
  seen.add(n)
  for q in pat.findall(path(n).read_text()):walk(q)
  out.append(n)
 walk(END);return out
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(projected=False):
 allmod=topo(); rec=''.join('%s  %s\n'%(digest(path(m)),path(m).relative_to(R)) for m in allmod)
 assert (P/'cold-dag-sha256.txt').read_text()==rec,'canonical dependency content, order or path differs'
 print('%d exact repository modules; %d from generic scalar transfer onward.'%(len(allmod),len(allmod)-allmod.index(GEN)),flush=True)
 if not(args.check or projected):return
 tool=os.environ.get('LEAN','lean'); env=dict(os.environ); roots=env.get('LEAN_PATH','').split(os.pathsep)
 if projected:mods=allmod[allmod.index(GEN):]
 else:mods=allmod
 with tempfile.TemporaryDirectory(prefix='sdirk8-depth-') as dest:
  d=Path(dest)
  if projected:
   # Lean namespace prefix resolution picks the first root. Symlink only dependencies,
   # never the modules being rebuilt or their output siblings.
   skip={m.replace('.','/') for m in mods}
   for v in roots:
    if not v:continue
    for ns in ['RKCert','RKResearch']:
     folder=Path(v)/ns
     if folder.is_dir():
      for f in folder.rglob('*'):
       if not f.is_file():continue
       rf=f.relative_to(Path(v));mod=str(rf).split('.')[0]; target=d/rf
       if mod in skip or target.exists():continue
       target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(f.resolve())
  env['LEAN_PATH']=str(d)+os.pathsep+os.pathsep.join(v for v in roots if v)
  for m in mods:
   f=path(m);obj=d/(m.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
   print(m,flush=True)
   subprocess.run([tool,'-j1','--root='+str(S if m.startswith('RKCert') else R),'-o',str(obj),str(f)],env=env,check=True,timeout=30)
  consumer=d/'PublicConsumer.lean';shutil.copyfile(P/'PublicConsumer.lean',consumer)
  subprocess.run([tool,'-j1','--root='+str(d),str(consumer)],env=env,check=True,timeout=30)
if __name__=='__main__':
 p=argparse.ArgumentParser();g=p.add_mutually_exclusive_group(required=True);g.add_argument('--plan',action='store_true');g.add_argument('--check',action='store_true');g.add_argument('--projected',action='store_true');args=p.parse_args();run(args.projected)
