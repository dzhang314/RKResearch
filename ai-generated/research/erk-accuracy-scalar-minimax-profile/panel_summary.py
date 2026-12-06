import json,gzip,collections,statistics,math
from pathlib import Path
P=json.load(gzip.open('scalar-groups.json.gz','rt'));S=json.load(gzip.open('scalar-scores.json.gz','rt'))
groups=collections.defaultdict(list)
for k,z in P.items():groups[z['literalTableauHash']].append(k)
names=[sorted(v,key=lambda k:(k.startswith('HeHuang'),k))[0]for v in groups.values()]
# Literal equality across representations, not proof that every distinct
# hash denotes a mathematically nonequivalent algebraic tableau.
ans={'entries':len(P),'literalRepresentations':len(groups),'literalDuplicates':[v for v in groups.values()if len(v)>1],
     'globalIntervalsResolved':sum(v['resolved']for v in S.values()),'maxRelativeWidth':max((v['upper']-v['lower'])/v['upper']for v in S.values()),
     'maxSplits':max(v['nodes']for v in S.values()),
     'signAlignmentEntries':dict(collections.Counter(v['signWitness']['status']for v in S.values())),
     'proofClasses':dict(collections.Counter(z['scalarProof']for z in P.values())),
     'interiorWitnesses':{k:S[k]['lower']/S[k]['verticesLower']for k in names if S[k]['lower']>S[k]['verticesLower']*1.000001 and S[k]['verticesLower']>0},
     'orders':{}}
for p in sorted({z['p']for z in P.values()}):
 ns=[k for k in names if P[k]['p']==p]
 A=[S[k]['scalarFullL1Ratio']for k in ns];G=[S[k]['groupL1FullL1Ratio']for k in ns]
 ans['orders'][str(p)]={'entries':sum(v['p']==p for v in P.values()),'literalRepresentations':len(ns),'constructionTags':len(set(P[k]['family']for k in ns)),
   'treeCount':P[ns[0]]['treeCount'],'profileCount':P[ns[0]]['profileCount'],'medianScalarFullL1Ratio':[statistics.median(v[i]for v in A)for i in (0,1)],
   'medianGroupedFullL1Ratio':[statistics.median(v[i]for v in G)for i in (0,1)],
   'minScalarFullL1Ratio':[min(v[i]for v in A)for i in (0,1)],'maxScalarFullL1Ratio':[max(v[i]for v in A)for i in (0,1)]}
Path('panel-summary.json').write_text(json.dumps(ans,sort_keys=True,indent=1,allow_nan=False)+'\n')
print(json.dumps(ans,sort_keys=True,indent=1))
