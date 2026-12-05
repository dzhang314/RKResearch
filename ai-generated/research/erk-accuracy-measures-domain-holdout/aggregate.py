from pathlib import Path
from collections import defaultdict
import json,hashlib,statistics,gzip
B=Path(__file__).resolve().parent
r=(B/'broad-results.json').read_bytes();d=json.loads(r);groups=defaultdict(list)
for row in d['data']:groups[(row[0],row[1],row[2],row[4],row[5])].append(row)
out=[]
for k,v in sorted(groups.items()):
    stats=[[float(f'{q:.10g}') for q in (min(x),statistics.median(x),max(x))] for i in range(6,15) for x in [[r[i] for r in v]]]
    out.append([*k,len(v),stats])
with gzip.GzipFile(filename='',fileobj=(B/'aggregates.json.gz').open('wb'),mode='wb',mtime=0,compresslevel=9) as z:z.write(json.dumps({'rawSha256':hashlib.sha256(r).hexdigest(),'rows':len(d['data']),'failureRecords':d['failures'],'keys':['method','system','domain','stepDivisor','bits'],'metrics':['localTruncation','peakTruncation','finalTruncation','localRoundoff','peakRoundoff','finalRoundoff','finalCombined','scaledQuantizationIncrement','scaledArithmeticIncrement'],'stats':['min','median','max'],'groups':out},separators=(',',':')).encode())
