#!/usr/bin/env python3
"""Fresh selected application checks, no reference duplication."""
from split_holdout import *
R={c['index']:c for c in gzread(HERE/'split-cells.json.gz')}
for i in (5,19):
    v=json.loads(json.dumps(run_case(i,fresh=True)));assert v==R[i],i
    print(v['id'],len(v['rows']),'exactly reproduced including work counts and prediction diagnostics',flush=True)
