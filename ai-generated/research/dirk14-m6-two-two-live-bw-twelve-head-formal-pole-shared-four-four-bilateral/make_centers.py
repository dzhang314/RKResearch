#!/usr/bin/env python3
"""Generate proposals only; later independently verify all disk inclusions or fail."""
from pathlib import Path
import json
import flint
from cover import load,early,next_exterior
from disks import propose,validate
G=load("fast"); flint.ctx.prec=1000
groups=[]
for a,entries in early(G,"fast"):
    group=[]; count=0
    for b in entries:
        p=propose(b["Q5"],"fifth")
        us=validate(G,"fast",b["Q5"],p)
        qq=[propose(next_exterior(b,u),"sixth") for u in us]
        count+=len(qq)
        group.append(dict(ix=b["ix"],sign=b["sign"],five=p,six=qq))
    print(f"Embedding {len(groups)+1}: proposed {len(group)} fifth sextics and {count} sixth sextics.",flush=True)
    groups.append(group)
Path("disks.json").write_text(json.dumps(groups,separators=(",",":"))+"\n")
