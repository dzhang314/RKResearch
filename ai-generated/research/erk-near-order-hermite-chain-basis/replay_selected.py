#!/usr/bin/env python3
import json
from compare import *
D={x['index']:x for x in gzread(OUT/'chain-cells.json.gz')}
for i in (5,20):
    d=json.loads(json.dumps(run_case(i,True)));assert d==D[i],i
    print(d['id'],len(d['groups']),'complete map/work/precision groups replayed')
