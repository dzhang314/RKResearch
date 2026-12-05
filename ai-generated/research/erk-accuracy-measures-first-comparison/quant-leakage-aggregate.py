from pathlib import Path
from collections import defaultdict
import json,hashlib,gzip,statistics
import numpy as np
B=Path(__file__).resolve().parent;raw=(B/'quant-leakage-test.json').read_bytes();rows=json.loads(raw)
groups=defaultdict(list)
for r in rows:groups[(r[0],r[1],r[3],r[4])].append(r)
out=[]
for k,v in sorted(groups.items()):
    stats=[]
    for i in (5,6,7):
        vals=[r[i] for r in v if r[i] is not None]
        stats.append([len(vals),*[float(f'{x:.9g}') for x in (statistics.median(vals),np.quantile(vals,.1),np.quantile(vals,.9))]] if vals else [0,None,None,None])
    out.append([*k,stats])
with gzip.GzipFile(filename='',fileobj=(B/'quant-leakage-aggregates.json.gz').open('wb'),mode='wb',mtime=0,compresslevel=9) as z:z.write(json.dumps({'rawSha256':hashlib.sha256(raw).hexdigest(),'rawRows':len(rows),'keys':['method','system','stepDivisor','bits'],'statistics':['count','median','p10','p90'],'values':['rawScaled','order1SubtractedScaled','qSpecificOrder2'],'groups':out},separators=(',',':')).encode())
