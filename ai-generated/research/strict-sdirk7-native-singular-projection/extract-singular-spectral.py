#!/usr/bin/env python3
"""Read the two generated Lean data declarations into the exact replay format."""
from pathlib import Path
import re,json,sys
P=Path(sys.argv[1])
out=[]
def decode(t):
    return [] if not t else [[int(k) for k in col.split(',')] for col in t.split(';')]
def parse(s,name):
    block=s.split('def '+name+' : ',1)[1].split('\n\n',1)[0]
    return {k:w for k,w in re.findall(r'^  (\w+) := (.+)$',block,re.M)}
def decimal_part(s):
    L=re.findall(r'singularDecodePower "([0-9,;\-]*)"',s)
    assert L or s=='[]'
    return [decode(l) for l in L]
for F in 'ZA':
    s=(P/f'SDIRKSevenSingularSpectral{F}Data.lean').read_text()
    pr=parse(s,f'singularProj{F}')
    G=[]
    for stride in (2,1,0):
        d=parse(s,f'singularQuart{F}{stride}')
        g={'stride':stride}
        for k in ('readScale','unitNorm'):g[k]=int(d[k])
        for k in ('readQuot','unitFactorWeight','unitLeadWeight'):g[k],=decimal_part(d[k])
        G.append(g)
    d=parse(s,f'singularGap{F}')
    ca=[decimal_part(d[k])[0] for k in ('const','lead')]
    out.append(dict(front=F,shift=24,norm=int(pr['norm']),z30=json.loads(pr['degree30']),
                 quartics=[json.loads(pr[f'stride{k}']) for k in (2,1,0)],
                 qWeights=decimal_part(pr['qWeight']),pWeights=decimal_part(pr['pWeight']),
                 quarticReads=[G,ca]))
json.dump(out,sys.stdout,separators=(',',':'))
print()
