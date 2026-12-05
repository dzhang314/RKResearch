"""Matched-model (same 28 models and baseline steps/precisions) point-error vs ensemble comparison."""
import argparse,gzip,json,sys
from pathlib import Path
import numpy as np
from roundoff_distribution_analysis import Panel,merge_scores

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--input',type=Path,required=True);p.add_argument('--constant',type=Path,required=True);p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--theory',type=Path,required=True);p.add_argument('--earth-cache',type=Path,required=True);p.add_argument('--atlas-cache',type=Path,required=True);p.add_argument('--spatial-cache',type=Path,required=True);p.add_argument('--output',type=Path,required=True);OP=p.parse_args()
    sys.path.insert(0,str(OP.tables_dir.resolve()));ds=json.load(gzip.open(OP.input,'rt'));st,base=merge_scores(OP.tables_dir,OP.constant,OP.theory)
    dirs={'earth':OP.earth_cache,'atlas':OP.atlas_cache,'spatial':OP.spatial_cache}
    table={}
    for s in ds['models']:
        rows=json.load(gzip.open(dirs[s['study']]/(s['id']+'.json.gz'),'rt'))[0]
        for r in rows:
            if r[3]==1:table[r[0],r[1],r[2],r[4]]=r[8]
    ans={}
    for pos in (False,True):
        P=Panel(ds,st,base,5,'published',pos)
        obs=P.value('fullIncrement','rms')[:,:,:1]
        old=np.array([[[[[table[k,m,0,q],table[k,m,1,q],0.] for m in P.methods]] for q in P.q] for k in P.cases])
        P.mesh=('base',);P.W=P.W[:,:,:1]*2
        data=[('point0',P.sign(old)[...,0]),('point1',P.sign(old)[...,1]),('ensemble256',P.sign(obs)[...,0])]
        out={}
        for label,Y in data:
            pr={c:P.X[None,:,None,:,P.cols.index(c)] for c in ('sumB','bL2','pathMajorant','theory/smallStepWithOracle')}
            pr['sameMethodConsensus']=P.consensus(Y,0)
            out[label]={c:P.metric(Y,X) for c,X in pr.items()}
        ans['positive' if pos else 'all']=out;print(pos,out)
    OP.output.write_text(json.dumps(ans,indent=1,sort_keys=True)+'\n')
