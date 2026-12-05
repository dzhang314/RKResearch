"""Exact-rational finite checks of the all-orders approximation construction. No fitted coefficients."""
from pathlib import Path
import sys,itertools,math,json,time,hashlib,argparse,gzip
from functools import cache
from concurrent.futures import ProcessPoolExecutor
import gmpy2 as G
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-accuracy-measures-high-order-trajectory',B.parent,B.parent.parent):
    if (p/'published-tableaux.json').exists():sys.path.insert(0,str(p));break
from tables import Q,fac,trees,size,table
def integ(nodes,end):
    out=[]
    for i,x in enumerate(nodes):
        coeff=[Q(1)];den=1
        for j,y in enumerate(nodes):
            if j!=i:
                den*=x-y;coeff=[r-y*s for r,s in zip([0]+coeff,coeff+[0])]
        out.append(sum(r*end**(k+1)/(k+1) for k,r in enumerate(coeff))/den)
    return tuple(out)
def stages(s,t):
    nodes=[Q(0)]+[t**(1<<(s-i)) for i in range(2,s+1)]
    A=[integ(nodes[:i],x) if i else tuple() for i,x in enumerate(nodes)];b=integ(nodes,Q(1))
    return nodes,A,b
def weight(A,b):
    @cache
    def ph(t):return [math.prod(a) for a in zip(*(ax(u) for u in t))] if t else [Q(1)]*len(b)
    @cache
    def ax(t):
        z=ph(t);return [sum(c*x for c,x in zip(r,z)) for r in A]
    return lambda t:sum(c*x for c,x in zip(b,ph(t)))
def run(job):
    s,D=job;t=Q(1,D);C,A,b=stages(s,t);w=weight(A,b)
    assert all(sum(r)==c for c,r in zip(C,A))
    assert all(sum(v*x**k for x,v in zip(C,b))==Q(1,k+1) for k in range(s))
    summary=[];full=hashlib.sha256()
    for grade in range(1,s+1):
        worst=Q(0);absolute=Q(0);nonzero=0;tree=''
        for tau in trees(grade):
            z=w(tau);err=z*fac(tau)-1;full.update(G.to_binary(err))
            if abs(err)>worst:worst=abs(err);tree=str(tau)
            absolute=max(absolute,abs(z-Q(1,fac(tau))));nonzero+=err!=0
        if D>=10**20:assert worst<Q(2,D)
        summary.append(dict(grade=grade,trees=len(trees(grade)),violations=nonzero,worst_relative=float(worst),worst_absolute=float(absolute),relative_witness_parenthesized_tree=tree))
    # A small collection of longer trees checks convergence to the truncated Taylor, not the full exact flow on longer trees.
    higher={}
    for k in (s+1,s+2):
        tstar=tuple(() for _ in range(k-1));kchain=()
        for _ in range(k-1):kchain=(kchain,)
        bent=((tuple(() for _ in range(k-3)),),)
        assert size(bent)==k
        higher[str(k)]=[float(w(x)) for x in (tstar,kchain,bent)];assert w(kchain)==0
    assert s==1 or (summary[0]['violations']==0 and summary[1]['violations']==0)
    assert s<3 or summary[2]['violations']>0
    return dict(stages=s,reciprocal_epsilon=D,stage_abscissa_exponents=[None]+[1<<(s-i) for i in range(2,s+1)],
       b1_log10_abs=float(G.log10(abs(b[0]))),b1_relative_to_asymptote=float(abs(b[0])*s*t**((1<<(s-1))-1)),worst_overall=max(x['worst_relative'] for x in summary),
       all_ordinary_residuals_sha256_gmpy2_binary=full.hexdigest(),through_target=summary,beyond_target_star_chain_bent=higher)
def main():
    p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=2);op=p.parse_args()
    jobs=[(s,n) for s in range(2,11) for n in (10,100,1000)]+[(11,10),(11,1000),(5,10**20),(5,10**30)]
    with ProcessPoolExecutor(max_workers=op.jobs) as pool:
        vals=[]
        for r in pool.map(run,jobs):
            vals.append(r);print(r['stages'],r['reciprocal_epsilon'],r['worst_overall'],r['b1_log10_abs'],flush=True)
    for s in range(2,12):
        sub=[v for v in vals if v['stages']==s]
        if s>2:assert all(v['worst_overall']>w['worst_overall'] for v,w in zip(sub,sub[1:]))
    out=dict(exact_rational_systems=len(vals),individual_ordinary_conditions=sum(h['trees'] for v in vals for h in v['through_target']),results=vals)
    with gzip.GzipFile(filename='',mode='wb',fileobj=open(B/'near-order.json.gz','wb'),mtime=0) as f:f.write(json.dumps(out,sort_keys=True,separators=(',',':')).encode())
if __name__=='__main__':main()
