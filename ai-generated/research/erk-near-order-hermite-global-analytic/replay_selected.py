#!/usr/bin/env python3
from benchmark_analytic import *
import json
D={x['index']:x for x in gzread(OUT/'transcendental-cells.json.gz')}
for i in (2,20):
    r=json.loads(json.dumps(run_case(i,True)))
    assert r==D[i],i
    print(r['id'],len(r['rows']),'all comparison, work and high-map checks replayed',flush=True)
