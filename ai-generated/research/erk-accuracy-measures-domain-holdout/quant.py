from broad_study import *
import importlib.util
from collections import defaultdict
base=prior
s=importlib.util.spec_from_file_location('period',base/'quant-period.py');P=importlib.util.module_from_spec(s);s.loader.exec_module(P)
D=json.loads((B/'broad-scores.json').read_text());prior=json.loads((base/'quant-period-results.json').read_text())
for m,(p,t) in suite.items():
    if m in prior:L=prior[m]['periodUpper'];ms=F(prior[m]['meanSquare'])
    else:L,ms=P.exact_mean_square(t[1],cap=2000000)
    D[m]['quantConsistencyRMS']=math.sqrt(float(ms)) if ms is not None else None
    D[m]['quantPeriodUpper']=L
    D[m]['quantMeanSquare']=str(ms) if ms is not None else None
print('exact quantization measures',sum(v['quantMeanSquare'] is not None for v in D.values()),'of',len(D),'max periods',max(v['quantPeriodUpper'] for v in D.values()))
(B/'broad-scores.json').write_text(json.dumps(D,indent=2))
