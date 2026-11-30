"""Lossless (bytewise declarations) stock check of the canonical star-gap module, with isolated IR compilation."""
import sys,subprocess,os,re,hashlib,time,resource
from pathlib import Path
name='SDIRK8StarGapWeightIndependentEighth';ns='RKCert.Portable.'+name;mp='RKCert.ReviewedNative.';base=mp+'SDIRK8StarGapWEParts.'
def run(lean,dst):
 dst=Path(dst).resolve();dst.mkdir(parents=True,exist_ok=True);assert not any(dst.iterdir()),'use a new empty directory'
 canon=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 s=canon.read_text();pre,arr=s.split('def outsideControlf',1);arr='def outsideControlf'+arr;tail='end '+ns+'\nend\n';assert arr.endswith(tail);arr=arr[:-len(tail)]
 groups=re.findall(r'(?m)(^def [^\n]+\n(?:^def [^\n]+\n){4}^theorem [^\n]+\n)',arr);assert len(groups)==22 and ''.join(groups)==arr
 print('canonical source sha256',hashlib.sha256(s.encode()).hexdigest(),'22 groups 110 data declarations',flush=True)
 opts='\n'.join(x for x in pre.splitlines() if x.startswith('set_option '))+'\n';env={**os.environ,'LEAN_PATH':str(dst)};mods=[]
 def module(n,imports,body):
  return 'module\n\n'+''.join('public import '+im+'\n' for im in imports)+'\n@[expose] public section\nnamespace '+ns+'\n'+opts+body+tail
 def compile(n,txt):
  f=Path(*n.split('.')).with_suffix('.lean');(dst/f.parent).mkdir(parents=True,exist_ok=True);(dst/f).write_text(txt);ts=time.monotonic()
  z=subprocess.run([lean,'-j1','--root=.','-o',str(f.with_suffix('.olean')),str(f)],cwd=dst,env=env,check=True);print('checked',n,'elapsed',round(time.monotonic()-ts,2),'cumulative peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)
 compile(base+'Common',pre.replace('public section','@[expose] public section')+tail);small=[];allrows=[];includes=[]
 for g in groups:
  key=g.split()[1][:-1];lines=g.splitlines(keepends=True);allrows.extend(lines)
  if not key.startswith('outside'):small.append(g);continue
  ims=[]
  for k,d in zip('FHUVA',lines[:5]):
   n=base+key[0].upper()+key[1:]+k;compile(n,module(n,[base+'Common'],d));ims.append(n)
  n=base+key[0].upper()+key[1:]+'Gate';compile(n,module(n,ims,lines[5]));includes.append(n)
 assert ''.join(allrows)==arr;smalln=base+'Small';compile(smalln,module(smalln,[base+'Common'],''.join(small)));includes.append(smalln)
 compile(mp+name,'module\n'+''.join('public import '+m+'\n' for m in includes))
 checks=[z.split()[1] for z in s.splitlines() if z.startswith('theorem ')];assert len(checks)==22
 f=dst/'Check.lean';f.write_text('module\npublic import '+mp+name+'\n'+''.join('#check '+ns+'.'+k+'\n' for k in checks))
 subprocess.run([lean,'-j1','--root=.','Check.lean'],env=env,cwd=dst,check=True)
 print('all 22 public names, 110 identical coefficient declarations, and the original gate; maximum subprocess KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
