"""Consistency-preserving output-weight quantization on the exact catalog."""
import argparse,json,gzip,sys,hashlib,itertools
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);a=P.parse_args();R=a.repo
S=R/'erk-accuracy-canonical-conditioning-empirical'
sys.path.insert(0,str(S));sys.path.insert(0,str(R/'erk-accuracy-scalar-minimax-profile'))
from catalog import catalog
from conditioning import Domain
from balanced import *
ctx.prec=448
T,H=catalog(R);O={};cache={}
for k in ('catalog.py','conditioning.py','conditioning-scores.json.gz'):H['erk-accuracy-canonical-conditioning-empirical/'+k]=hashlib.sha256((S/k).read_bytes()).hexdigest()
for k,z in sorted(T.items(),key=lambda kv:(kv[0]=='HeHuangQD4',kv[0])):
    h=z['literalTableauHash']
    R0={'order':z['order'],'family':z['family'],'group':z['group'],'literalTableauHash':h,'formats':{}}
    if h in cache:
        R0['literalAliasOf']=cache[h];R0['formats']=O[cache[h]]['formats'];O[k]=R0;continue
    cache[h]=k;ctx.prec=448;D=Domain(z);A,b=z['table']
    for q in (11,24,53):
        op=[bracket(D,v,q)for v in b];v=balance(op);v['weights']=len(b);v['extended']=multineighbor(op,q)
        if len([d for d in op if len(d['choices'])>1])<=14:
            # Independent exhaustive optimum for all small option sets.
            B=[]
            for y in itertools.product(*(d['choices']for d in op)):
                if sum(y)!=1:continue
                e=max(d['cost'][d['choices'].index(x)][1]for x,d in zip(y,op))
                f=sum(x!=d['nearest']for x,d in zip(y,op));B.append((e,f))
            assert (bool(B)==v['feasible'])
            if B:assert min(B)==(Q(v['minimaxCostBounds'][1]),v['flips'])
            v['exhaustiveCrosscheck']=True
        else:v['exhaustiveCrosscheck']=False
        # Compact proof inputs: exact neighboring floats and cost bounds.
        v['brackets']=[{'choices':list(map(str,d['choices'])),'cost':[[str(x)for x in v]for v in d['cost']],
                        'sourceInterval':list(map(str,d['sourceInterval'])),'complete':d['complete']}for d in op]
        R0['formats'][str(q)]=v
    O[k]=R0;Domain.value.cache_clear()
    print(k,z['order'],[(q,w['nearestConsistencyResidual'],w['feasible'],w.get('flips'),w['bracketComplete'],w['extended']['feasible'],w['extended'].get('searchRadius'))for q,w in R0['formats'].items()],flush=True)
with gzip.GzipFile('balanced-weights.json.gz','wb',mtime=0)as f:f.write(json.dumps(O,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
Path('input-hashes.json').write_text(json.dumps(H,sort_keys=True,indent=1)+'\n')
