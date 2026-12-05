"""Public compact summaries of the individual-start datasets."""
from pathlib import Path
from collections import defaultdict
import json,hashlib,gzip,statistics
import numpy as np
B=Path(__file__).resolve().parent
summary={}
for name,keys,indices in [('local',(0,1,3),(4,5,6)),('roundoff',(0,1,3),(4,5,6)),('holdout',(0,1,3),tuple(range(4,25))),('increment',(0,1,3,4),(5,6,7))]:
    raw=(B/(name+'.json')).read_bytes();rows=json.loads(raw)
    groups=defaultdict(list)
    for r in rows:groups[tuple(r[k] for k in keys)].append(r)
    compact=[]
    for k,v in sorted(groups.items()):
        stats=[]
        for i in indices:
            vals=[r[i] for r in v if r[i] is not None]
            stats.append([len(vals),*[float(f"{x:.9g}") for x in (statistics.median(vals),np.quantile(vals,.1),np.quantile(vals,.9))]] if vals else [0,None,None,None])
        compact.append([*k,len(v),stats])
    summary[name]={'rawSha256':hashlib.sha256(raw).hexdigest(),'rawRows':len(rows),'groupKeys':keys,'statIndices':indices,'stats':['count','median','p10','p90'],'groups':compact}
with gzip.GzipFile(filename='',fileobj=(B/'aggregates.json.gz').open('wb'),mode='wb',mtime=0,compresslevel=9) as z:
    z.write(json.dumps(summary,separators=(',',':')).encode())
