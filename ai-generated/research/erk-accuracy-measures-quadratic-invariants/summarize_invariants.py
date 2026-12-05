from pathlib import Path
import json,gzip,math,statistics
from itertools import combinations
from collections import defaultdict
import numpy as np
from scipy.stats import rankdata
B=Path(__file__).resolve().parent
D=json.loads(gzip.decompress((B/'invariants-results.json.gz').read_bytes()));S=D['scores'];Z=D['cases'];stats={}
FAM=['published5','p5','1/720','1/1000','p2','p6','p7','p8']
MET=['pair_Frobenius','pair_sup','all_tree_L2','relative_max','chain']
def panel(p):
    if p.startswith('1/'):return [n for n,s in S.items() if s['family']=='matched R: '+p]
    return [n for n,s in S.items() if s['p']==int(p[-1]) and (s['group']=='published' if p.startswith('published') else s['group']!='matched R')]
def rho(x,y):
    if len(set(x))<2 or max(y)-min(y)<=max(1e-47,1e-11*max(y)):return None
    return float(np.corrcoef(rankdata(x),rankdata(y))[0,1])
def avg(v):
    v=[z for z in v if z is not None];return None if not v else statistics.mean(v)
def med(v):
    v=[z for z in v if z is not None];return None if not v else statistics.median(v)
def groups(z):return [('global',[(k,q) for k,q in z.items() if k!='rayleigh-gradient-sphere']),('nonlinear',[(k,q) for k,q in z.items() if k not in ('rayleigh-gradient-sphere','harmonic-rotation')])]
for p in FAM:
    idx=panel(p);x={k:[S[n][k] for n in idx] for k in MET}
    per={}
    for name,zz in Z.items():
        hs=zz['initially_measured'];nc=len(hs[idx[0]][0])
        per[name]={k:med(rho(xx,[hs[n][row][c] for n in idx]) for row in (2,5) for c in range(nc)) for k,xx in x.items()}
    s={g:{k:avg(v[k] for n,v in z) for k in MET} for g,z in groups(per)}
    end={}
    if not p.startswith('1/'):
      for bits in (208,53,24,11):
        for tag,target in [('state',4),('invariant',5)]:
          loss={}
          for n,zz in Z.items():
            rows={(r[0],r[1],r[2],r[3]):r for r in zz['trajectory']}; nc=1 if target==4 else len(list(rows.values())[0])-5
            loss[n]={k:med(rho(xx,[rows[m,bits,div,128][target+c] for m in idx]) for div in (1,2) for c in range(nc)) for k,xx in x.items()}
          end[f'{tag}@{bits}']={k:avg(v[k] for n,v in loss.items() if n not in ('rayleigh-gradient-sphere','harmonic-rotation')) for k in MET}
    stats[p]={'n':len(idx),'local_mean_spearman':s,'local_by_equation':per,'final_nonlinear_mean_spearman':end}
# p2 drop slopes using last adjacent powers-of-four steps at both states; per physical ODE median.
orders={}
for name,z in Z.items():
    out={}
    for m in ['explicit midpoint','Ralston 2','Heun 2']:
        obs=z['initially_measured'][m]
        vals=[math.log(a/b,4) for j in [0,3] for a,b in zip(obs[j+1],obs[j+2]) if a>0 and b>0]
        out[m]=statistics.median(vals)
    orders[name]=out
W={'summary':stats,'p2_observed_local_orders':orders}
(B/'geometric-summary.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
print('global certified:',D['symbolic_invariant_check'],'rowcount',sum(len(v['trajectory']) for v in Z.values()),'fails',sum(len(v['failures']) for v in Z.values()))
for p in FAM:print(p,{k:round(v or 0,3) for k,v in stats[p]['local_mean_spearman']['nonlinear'].items()}, 'long-traj hi',stats[p]['final_nonlinear_mean_spearman'].get('invariant@208'))
print('p2 slopes',[(n,[round(y,3) for y in x.values()]) for n,x in orders.items()])
print('p2 scores',[(m,S[m]['levels']) for m in panel('p2')]);print('p5 pseudo vanishes',[(n,m['levels']) for n,m in S.items() if m['p']==5 and m['pair_Frobenius']==0][:4])
print('p5 final',stats['p5']['final_nonlinear_mean_spearman'])
