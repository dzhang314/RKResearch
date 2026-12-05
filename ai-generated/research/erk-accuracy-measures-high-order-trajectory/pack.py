"""Keep only small per-structure aggregates + failures on main, not full trajectories."""
import json,gzip,hashlib
from pathlib import Path
from statistics import median
from collections import defaultdict,Counter
B=Path(__file__).parent
raw=gzip.decompress((B/'trajectories.json.gz').read_bytes());z=json.loads(raw)
cases={r['key']:r for r in json.loads((B/'cases.json').read_text())};scores=json.loads((B/'scores.json').read_text());groups=defaultdict(list)
use='trunc_first trunc_peak trunc_final coeff_final arithmetic_final total_final inc_coeff inc_arithmetic'.split()
for row in z['data']:
    r=dict(zip(z['columns'],row));s=cases[r['problem']]
    if s.get('stress') or r['problem']=='HIRES early transient' or 'unit-scaled' in r['problem']:continue
    groups[(r['method'],s['model'],r['q'])].append(r)
result={
 'description':'Medians across successful designs/grid/horizon within (method,structural RHS,precision). Excludes deliberately Kaps stress, coarse HIRES and duplicate unit control. For failures and exact configuration use replay; values rounded to 10 significant digits.',
 'raw_sha256_uncompressed':hashlib.sha256(raw).hexdigest(),
 'success':len(z['data']),'attempted':len(z['data'])+len(z['failures']),
 'n_methods':len(scores),'n_structures':len(set(s['model'] for s in cases.values())),
 'failure_cells':sorted([list(k)+[v] for k,v in Counter((x[0],x[2],x[4]) for x in z['failures']).items()]),
 'columns':['method','structure','bits','successful_endpoint_rows']+use,
 'data':[[*k,len(rr),*[float(format(median(r[c] for r in rr),'.10g')) for c in use]] for k,rr in sorted(groups.items())]}
with gzip.GzipFile(B/'aggregates.json.gz','wb',mtime=0) as f:f.write(json.dumps(result,separators=(',',':')).encode())
print(result['success'],result['attempted'],len(result['data']),result['raw_sha256_uncompressed'])
