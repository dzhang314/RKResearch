"""Nested field/subtype/template sensitivity for the pinned dysts control run."""
import json, argparse,itertools,math,collections
import numpy as np
from scipy.stats import spearmanr
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('raw',type=Path);P.add_argument('--output',type=Path);args=P.parse_args()
d=json.loads(args.raw.read_text());rows=[r for r in d['cases'] if r['status']=='run'];tags=d['tableauTags'];sc=d['scores']
def group(records,keys,index):
    if not records:return None
    if not keys:return float(np.mean([r[index] for r in records if r[index] is not None]))
    gs=collections.defaultdict(list)
    for r in records:gs[r[keys[0]]].append(r)
    vs=[group(v,keys[1:],index) for v in gs.values()];vs=[v for v in vs if v is not None]
    return float(np.mean(vs)) if vs else None
def sweep(panel,mesh,score,drop=None):
    ms=[m for m in d['methods'] if (panel=='with-contrast' or tags[m]['group']=='published') and tags[m]['family']!=drop];out=[]
    for r in rows:
        a=r['estimates'];pa=collections.defaultdict(list);re=collections.defaultdict(list)
        for m,l in itertools.combinations(ms,2):
            ff=tuple(sorted([tags[m]['family'],tags[l]['family']]))
            u,v=a[m][mesh],a[l][mesh]
            if ff[0]==ff[1] or u is None or v is None:continue
            # Quantize to convergence-digit reports only to avoid fabricating
            # discriminations from numerical roundoff between exact aliases.
            u,v=float(f'{u:.9g}'),float(f'{v:.9g}')
            if u==v:continue
            a0,b0=sc[m][score],sc[l][score];pa[ff].append((1+np.sign(u-v)*np.sign(a0-b0))/2)
            if min(a0,b0,u,v)>0:re[ff].append(abs(math.log10(u/v)-math.log10(a0/b0)))
        if not pa:continue
        item={k:r[k] for k in ('name','subtype','field','possibleKink')}
        item['template']=r['polySupport'] or r['name']
        item['c']=float(np.mean([np.mean(v) for v in pa.values()]))
        item['log']=float(np.mean([np.mean(v) for v in re.values()])) if re else None
        out.append(item)
    return out
keyseq=('field','subtype','template')
ans={'wheelSHA':d['wheelSHA'],'nAttempted':len(d['cases']),'nEligible':len(rows),'nVariables':sorted(set(r['dimension'] for r in rows)),
     'fieldCounts':dict(collections.Counter(r['field'] for r in rows)),
     'nestedStrata':len(set((r['field'],r['subtype']) for r in rows)),'possibleKink':sum(r['possibleKink'] for r in rows),
     'exactSupportEligible':sum(r['polySupport'] is not None for r in rows),'supportTemplates':len(set(r['polySupport'] for r in rows if r['polySupport']))}
meshdev=[np.median([abs(math.log2(b/a)) for a,b in r['estimates'].values() if a and b]) for r in rows];ans['meshPrincipalEstimateAbsLog2DiffQ50Q90Q95Max']=np.quantile(meshdev,[.5,.9,.95,1]).tolist()
for panel in ('published','with-contrast'):
    if panel=='with-contrast' and not any(v['group']!='published' for v in tags.values()):continue
    ans[panel]={}
    for k in ('chainError','relativeTreeLinf','treeL1','treeL2','treeLinf','branchedL2'):
        obs=sweep(panel,1,k);fams=sorted(set(v['family'] for v in tags.values() if panel=='with-contrast' or v['group']=='published'))
        robust={}
        for nom in ('field','subtype'):
            labs=sorted(set(r[nom] for r in obs))
            vals=[group([r for r in obs if r[nom]!=l],keyseq,'c') for l in labs]
            robust['drop_'+nom]=[min(vals),max(vals)]
        famsoup=[group(sweep(panel,1,k,drop=ff),keyseq,'c') for ff in fams];robust['drop_tableau_family']=[min(famsoup),max(famsoup)]
        ans[panel][k]={'perSystem':group(obs,(),'c'),'perField':group(obs,('field',),'c'),'nested':group(obs,keyseq,'c'),'coarseNested':group(sweep(panel,0,k),keyseq,'c'),'nestedSmoothOnly':group([r for r in obs if not r['possibleKink']],keyseq,'c'),'log10PositivePairError':group(obs,keyseq,'log'),'sensitivity':robust,
            'byField':{t:group([r for r in obs if r['field']==t],('subtype','template'),'c') for t in sorted(set(r['field'] for r in obs))}}
if args.output:args.output.write_text(json.dumps(ans,indent=2,allow_nan=False)+'\n')
else:print(json.dumps(ans,indent=2))
