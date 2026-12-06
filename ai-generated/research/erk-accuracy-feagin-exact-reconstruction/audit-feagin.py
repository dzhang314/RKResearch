"""Full exact all-tree check and independent primitive-element replay."""
from feagin import *
from audit import audit
from replay import check
from profiles import compute
T=json.load(open('feagin-exact-tables.json'));P={};R={};I={};S={}
for k,z in T.items():
 x,y=audit(k,z,True);P[k]=x;R[k]=y
 dump('feagin-audit.json',P);gzwrite('feagin-residuals.json.gz',R)
 print(k,[(n,v['formalNonzero'],v['treeCount'])for n,v in x['gradeChecks'].items()],flush=True)
 I[k]=check(z,x,y);dump('feagin-independent-replay.json',I)
 print('Independent primitive-element replay',I[k],flush=True)
 S[k]=compute(z,y,x);gzwrite('feagin-scores.json.gz',S)
