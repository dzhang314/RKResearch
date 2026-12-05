"""Domain-balanced within-order ranks; predictions not fitted to these trajectories."""
from collections import defaultdict,Counter
from statistics import mean,median
from pathlib import Path
import json,gzip,math,warnings
import numpy as np
from scipy.stats import rankdata
B=Path(__file__).parent
D=json.load(gzip.open(B/'trajectories.json.gz')); M=json.loads((B/'scores.json').read_text()); S={x['key']:x for x in json.loads((B/'cases.json').read_text())}
data=[dict(zip(D['columns'],r)) for r in D['data']]
def corr(x,y):
    a,b=rankdata(x),rankdata(y)
    if len(set(a))<2 or len(set(b))<2:return None
    return float(np.corrcoef(a,b)[0,1])
def diag(p,pub,sub,variable,candidates):
    methods=[k for k,s in M.items() if s['order']==p and (not pub or s['group']=='published')]
    group=defaultdict(list)
    for r in data:
        k=r['problem'];sp=S[k];m=r['method'];h=r['horizon']
        if m not in methods or sp.get('stress') or sp['key']=='HIRES early transient' or (sp['model']=='sir' and 'scaled' in k):continue
        if not sub(sp):continue
        if variable.startswith('trunc') and r['q']!=53:continue
        if 'first' in variable or variable.startswith('inc_'):
            if h!=min(sp['times']):continue
        group[(k,r['grid'],r['q'],h)].append(r)
    out={}
    for met in candidates:
        dom=defaultdict(list);cells=0;degenerate=0
        for (k,d,q,h),rr in group.items():
            if len(rr)!=len(methods):continue
            key=met.replace('{q}',str(q));x=[M[r['method']][key] for r in rr];y=[r[variable] for r in rr]
            z=corr(x,y)
            if z is None:degenerate+=1;continue
            dom[S[k]['domain']].append(z);cells+=1
        vals={k:median(v) for k,v in dom.items()}
        out[met]=dict(rho=mean(vals.values()) if vals else None,domain_medians=vals,n_domains=len(vals),complete_cells=cells,constant_cells=degenerate)
    return out
def main():
    fields=dict(all=lambda s:True,affine_autonomous=lambda s:s['augmented_affine'],nonlinear_autonomous=lambda s:s['autonomous'] and not s['augmented_affine'],nonautonomous=lambda s:not s['autonomous'])
    out={}
    for p in [5,6,7,8]:
        for pub in [False,True]:
            # With two or three independent methods rank correlations would imply false resolution.
            if sum(m['order']==p and (not pub or m['group']=='published') for m in M.values())<4:continue
            for subgroup,sub in fields.items():
                if subgroup!='all' and p!=5:continue
                for var,metrics in [('trunc_final',['treeL1','treeL2','treeLinf','relativeTreeLinf','chainError','branchedL2']),('trunc_first',['treeL2','relativeTreeLinf','chainError']),('inc_coeff',['sumB','roundedConsistency{q}','roundedOrder2{q}']),('inc_arithmetic',['sumB','absolutePathMajorant'])]:
                    k=f"{p}/{'published' if pub else 'all'}/{subgroup}/{var}"
                    out[k]=diag(p,pub,sub,var,metrics)
    summary={k:{m:(None if v['rho'] is None else round(v['rho'],3)) for m,v in a.items()} for k,a in out.items()}
    valid={(r['problem'],r['method'],r['grid'],r['q'],r['horizon']):r for r in data}
    sir=0
    for k,r in valid.items():
        if k[0]!='SIR physical':continue
        d=valid[('SIR unit-scaled',)+k[1:]]
        assert all(r[z]==d[z] for z in D['columns'][6:]);sir+=1
    cmp={}
    for qq in (11,24,53):
        cells=[r for r in data if r['q']==qq and r['grid']==2 and r['horizon']==max(S[r['problem']]['times']) and not S[r['problem']].get('stress') and 'HIRES early' not in r['problem'] and 'scaled' not in r['problem']]
        blocks=defaultdict(list)
        for r in cells:blocks[S[r['problem']]['domain']].append(int(r['arithmetic_final']>r['trunc_final']))
        cmp[qq]=float(mean(mean(v) for v in blocks.values()))
    print('completed/attempted',len(data),len(data)+len(D['failures']))
    print('fails by condition',dict(Counter(r[0] for r in D['failures'])))
    print('RHS models, domains, designs',len({s['model'] for s in S.values()}),len({s['domain'] for s in S.values()}),len(S))
    print('SIR dimensionless unit-control equal',sir,'comparisons')
    print('fraction arithmetic > truncation (descriptive; balanced domain, fine longest grids)',cmp)
    for k,vs in summary.items():print(k,vs)
    (B/'analysis.json').write_text(json.dumps(dict(rank_correlations=out,arithmetic_exceeds_truncation=cmp,sir_unit_invariance=sir),separators=(',',':'))+'\n')
if __name__=='__main__':main()
