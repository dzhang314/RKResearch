#!/usr/bin/env python3
"""Fresh exact-output reproduction of two representative cases, no cache reads."""
from trajectory import *
R={(r['model'],r['state']):r for r in gzread(HERE/'reference-trajectories.json.gz')}
rows=gzread(HERE/'trajectory-cells.json.gz')
for c in case_records():
    key=(c['mi'],c['state'])
    if key not in ((3,0),(47,1)):continue
    n=R[key]['nMax'];r=reference(c,n)
    assert r==R[key],key
    out=[]
    for p,div,q,hor in design(c):
        for mode in ('hermite','taylor'):out.extend(method_path(c,r,p,div,q,mode,hor))
    assert out==[x for x in rows if (x['model'],x['state'])==key],key
    print(key,'fresh exact reference and',len(out),'trajectory rows reproduced',flush=True)
