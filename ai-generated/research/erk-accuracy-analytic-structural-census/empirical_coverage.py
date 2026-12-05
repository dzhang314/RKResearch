"""Do exact structural template groups imply common numerical performance ordering?"""
import argparse,gzip,json,math,statistics,itertools
from collections import Counter,defaultdict
from pathlib import Path
B=Path(__file__).resolve().parent;p=argparse.ArgumentParser()
for k in ('census','gaps'):p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--observations',type=Path,default=B/'performance-inputs.json.gz');p.add_argument('--analytic',type=Path,default=B);a=p.parse_args()
def rd(p):
 b=p.read_bytes();return json.loads(gzip.decompress(b) if b[:2]==b'\x1f\x8b' else b)
old=rd(a.census/'census-results.json.gz')['rows'];gap=rd(a.gaps/'census-increment.json.gz');rows=old+list(gap['additional'].values());gr=defaultdict(list)
for r in rows:gr[r['group']].append(r)
ana=rd(a.analytic/'analytic-census.json.gz');fi=rd(a.analytic/'interaction-refinement.json')['tested_for_interaction'];obs=rd(a.observations)
dat={(r[0],r[1]):r[2:] for r in obs['rows'] if all(q is not None and math.isfinite(q) for q in r[2:])}
keys={}
for n,rr in gr.items():
 cand=next((r for r in rr if 'signature' in r),None)
 if cand is not None:k=cand['kind']+':'+cand['signature'];r=cand
 else:
  vv=ana['attempts'][n][-1]
  if vv[2]!='accepted':continue
  study,mid,_,base=vv[:4];r=next(t for t in rr if t['study']==study and t['id']==mid);k='analytic:'+base+(':'+fi[mid][1] if mid in fi else '')
 keys[n]=dict(signature=k,study=r['study'],id=r['id'],domain=r['domain'])
def order(vals,tol):
 return tuple(0 if abs(a-b)<=tol*max(abs(a),abs(b)) else 1 if a>b else -1 for a,b in itertools.combinations(vals,2))
def distance(v,w):return statistics.mean(abs(x-y)/2 for x,y in zip(v,w))
def quant(x):
 x=sorted(x)
 def qq(p):
  t=(len(x)-1)*p;i=int(t);return x[i]+(t-i)*(x[min(i+1,len(x)-1)]-x[i])
 return None if not x else {'n':len(x),'minimum':x[0],'median':qq(.5),'q90':qq(.9),'maximum':x[-1]}
def study(tol):
 A={n:order(dat[k['study'],k['id']],tol) for n,k in keys.items() if (k['study'],k['id']) in dat}
 groups=defaultdict(list)
 for n in A:groups[keys[n]['signature']].append(n)
 selected=[v[0] for v in groups.values()];hist=Counter(A[n] for n in selected)
 raw_same=[];raw_diff=[];by=[]
 for i,j in itertools.combinations(A,2):
  u=keys[i];v=keys[j];d=distance(A[i],A[j])
  if u['signature']==v['signature']:
   raw_same.append(d);by.append([i,j,d,u['study'],v['study']])
  elif u['domain']==v['domain'] and u['study']==v['study']:raw_diff.append(d)
 dist=[distance(A[i],A[j]) for i,j in itertools.combinations(selected,2)]
 ss=defaultdict(list)
 for n in selected:ss[keys[n]['study']].append(n)
 # Selection of a representative in a repeated template group is arbitrary; show alternative representatives below.
 def freq(ns):
  cs=Counter(A[n] for n in ns);return dict(n_templates=len(ns),different_pair_patterns=len(cs),most_common_counts=[t[1] for t in cs.most_common(5)],with_strict_total_order=sum(0 not in A[n] for n in ns))
 return {'covered_family_candidates':len(A),'by_source':{s:freq(ns) for s,ns in ss.items()},'first_per_template':freq(selected),'last_per_template':freq([v[-1] for v in groups.values()]),'different_template_distances':quant(dist),'same_signature_distances':quant(raw_same),'comparison_distinct_signature_same_study_and_domain':quant(raw_diff),'same_template_all_pairs':by}
ans={'chosen_methods':obs['methods'],'protocol':obs['protocol'],'all_complete_scores':len(dat),'results':{str(t):study(t) for t in [1e-8,1e-10,1e-12]}}
(B/'empirical-coverage.json').write_text(json.dumps(ans,separators=(',',':'))+'\n');z=ans['results']['1e-10']
print({k:v for k,v in z.items() if k not in ('by_source','same_template_all_pairs')});print(z['same_template_all_pairs']);print(z['by_source'])
