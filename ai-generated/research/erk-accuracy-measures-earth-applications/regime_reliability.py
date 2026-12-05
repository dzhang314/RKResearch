"""Paired state/grid rank consistency, computed inside existing kernel streams, not new solves.
Input --atlas-dir here is a locally replayed application-atlas source with its cache directory.
"""
import argparse,json,gzip,itertools,statistics as st
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from earth_atlas import S as earth
from spatial_atmosphere import S as spatial
pp=argparse.ArgumentParser();pp.add_argument('--scores',type=Path,required=True);pp.add_argument('--atlas-dir',type=Path,required=True);pp.add_argument('--earth-dir',type=Path,required=True);pp.add_argument('--spatial-dir',type=Path,required=True);pp.add_argument('--output',type=Path);args=pp.parse_args()
ss=json.loads(args.scores.read_text());methods=[m for m,z in ss.items() if z['order']==5 and z['group']=='published'];families={m:ss[m]['family'] for m in methods}
def avg(o):
    if len(o[0][0])==0:return st.mean(v for k,v in o)
    x=defaultdict(list)
    for k,v in o:x[k[0]].append((k[1:],v))
    return st.mean(avg(y) for y in x.values())
agg=defaultdict(list)
for src,meta,d in [('broad',json.loads((args.atlas_dir/'catalog.json').read_text()),args.atlas_dir),('earth',earth,args.earth_dir),('spatial',spatial,args.spatial_dir)]:
 for x in meta:
    id=x['id']
    if id in ('ramanless-lossy-dimer','goodwin-wage-employment'):continue
    # Read only cases actually released in this source; metadata can be the 50-case frozen version.
    rr=json.load(gzip.open(d/'cache'/(id+'.json.gz'),'rt'))[0]
    vals={(r[1],r[2],r[3],r[4]):r for r in rr}
    lab=(src,x.get('broad_domain',x['domain']),x['subtype'],x['duplicate_group'])
    for ix,ch in ((5,'trunc'),(6,'coeff'),(8,'arith')):
     for panel in ('all','positive'):
      for shift,cells in [('state',[((0,1),(1,1)),((0,2),(1,2))]),('mesh',[((0,1),(0,2)),((1,1),(1,2))]),('both',[((0,1),(1,2)),((0,2),(1,1))])]:
        votes=[]
        for q in ([53] if ch=='trunc' else [11,24,53]):
         for m,n in itertools.combinations(methods,2):
          f0=tuple(sorted((families[m],families[n])))
          if f0[0]==f0[1] or (panel=='positive' and any(ss[v]['sumB']!=1 for v in (m,n))):continue
          for c1,c2 in cells:
            sign=lambda c:np.sign(float(f'{vals[(m,)+c+(q,)][ix]:.9g}')-float(f'{vals[(n,)+c+(q,)][ix]:.9g}'))
            # One replicate tie counts half; two ties convey no ranking.
            a,b=sign(c1),sign(c2)
            if a or b:votes.append(((q,f0),float((1+a*b)/2)))
        if votes:agg[ch,panel,shift].append((lab,avg(votes)))
out={'/'.join(key):dict(agreement=avg(obs),bySource={s:avg([(k[1:],v) for k,v in obs if k[0]==s]) for s in set(k[0] for k,v in obs)}) for key,obs in agg.items()}
for key in out:print(key,round(out[key]['agreement'],4))
if args.output:args.output.write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
