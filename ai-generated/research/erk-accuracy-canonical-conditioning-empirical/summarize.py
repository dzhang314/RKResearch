"""Compact exact score-profile reductions and descriptive rank dependence."""
import json,gzip,itertools
from collections import defaultdict
from pathlib import Path
from scalar_profile import Q
from statistics import mean
S=json.load(gzip.open('conditioning-scores.json.gz','rt'))
G=defaultdict(list)
for k,z in S.items():G[z['literalTableauHash']].append(k)
names=[sorted(v,key=lambda k:(k.startswith('HeHuang'),k))[0]for v in G.values()]
def family(k):
 f=S[k]['family'];return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def sign(a,b):
 a,b=tuple(map(Q,a)),tuple(map(Q,b));return 1 if a[0]>b[1]else(-1 if a[1]<b[0]else 0)
out={'formulaEntries':len(S),'literalRepresentations':len(G),'certifiedCanonicalEntries':sum(v['reduction']['canonicalCertified']for v in S.values()),
     'reducedEntries':sum(v['reduction']['stagesAfterReduction']<len(sum(v['reduction']['classesOriginalIndices'],[]))for v in S.values()),'strictScoreReductions':{},'rankAgreement':{}}
for f in ('W1','D1max','D1sum'):
 out['strictScoreReductions'][f]={k:float(Q(z['canonical'][f][1])/Q(z['raw'][f][0]))for k,z in S.items()if Q(z['canonical'][f][1])<Q(z['raw'][f][0])}
for p in sorted(set(v['order']for v in S.values())):
 ns=[k for k in names if S[k]['order']==p]
 V=defaultdict(list)
 for a,b in itertools.combinations(ns,2):
  f=tuple(sorted((family(a),family(b))))
  if f[0]==f[1]:continue
  z,w=S[a]['canonical'],S[b]['canonical'];x=sign(z['W1'],w['W1'])
  V[f].append([(1+x*sign(z[m],w[m]))/2 for m in ('D1max','D1sum','sumAbsB','maxA')])
 if V:
  out['rankAgreement'][str(p)]={'literalMethods':len(ns),'familyPairs':len(V),'formulaPairs':sum(map(len,V.values())),
       'W1vs':dict(zip(('D1max','D1sum','sumAbsB','maxA'),[mean(mean(v[i]for v in a)for a in V.values())for i in range(4)]))}
Path('profile-summary.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
print(json.dumps(out,indent=1,sort_keys=True))
