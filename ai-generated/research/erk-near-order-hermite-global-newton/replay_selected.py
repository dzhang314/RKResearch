#!/usr/bin/env python3
"""Recompute tensor and fast rows from the pinned references for two models."""
from fast_benchmark import *
R={c['index']:c for c in gzread(HERE/'newton-cells.json.gz')}
for i in (5,19):
    a=run_case(i,fresh=True)
    b=extend_case(i,previous=a,fresh=True)
    assert json.loads(json.dumps(b))==R[i],i
    print(b['id'],len(b['rows']),'all three implementations and map/work checks exactly replayed',flush=True)
