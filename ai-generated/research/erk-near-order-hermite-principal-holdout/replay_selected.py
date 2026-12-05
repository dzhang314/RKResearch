#!/usr/bin/env python3
"""Fresh independent-case replay, without using or rewriting cached case files."""
from holdout import *
R={c['index']:c for c in gzread(HERE/'holdout-cells.json.gz')}
for i in (2,20,30):
    v=run_model(i,fresh=True)
    assert v==R[i],i
    print(i,v['id'],len(v['rows']),'exactly reproduced with all prediction vectors, reference endpoints and diagnostics',flush=True)
