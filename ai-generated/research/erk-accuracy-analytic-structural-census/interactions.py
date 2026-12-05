"""Distinguish additive vs multiplicative coupling where the coarser analytic invariant ties."""
from pathlib import Path
from collections import defaultdict
import signal,json,gzip,itertools
import exp_census as E
from analytic_audit import changed
from exp_census import sp
def interaction(x,f):
    rows,gen,new=E.symbolic(x,f,lift=True);L=len(x);d=L-1
    assert d<=6 # only refine known collisions; no factorial explosion for high dimensions
    carr=[]
    for z in new:
        z=sp.cancel(z,extension=True);sy=z.free_symbols;var=[]
        for j in range(L):var.append([k for k in (x[j],gen.get(('E',j)),gen.get(('H',j))) if k in sy])
        def both(i,j):return int(any(sp.cancel(z.diff(a,b),extension=True)!=0 for a in var[i] for b in var[j]))
        carr.append({(i,j):both(i,j) for i in range(L) for j in range(i+1,L)})
    def perm(q):
        qt=(*q,d);return tuple((tuple(rows[i][j] for j in qt),tuple(carr[i][tuple(sorted((v,w)))] for v,w in itertools.combinations(qt,2))) for i in q)
    canon=min(perm(q) for q in itertools.permutations(range(d)));return E.hashlib.sha256(repr((d,canon)).encode()).hexdigest()[:24]
def main():
    old=E.C.readj(E.a.out);r,get=E.inputs();lookup={(z['study'],z['id']):z for z in r};out={};allkeys={}
    for gr,v in old['attempts'].items():
        row=v[-1]
        if row[2]=='accepted':
            sig=row[3]
            if len(old['examples'][sig])>1:
                n=row[1];x,f=get(lookup[row[0],n]);signal.signal(signal.SIGALRM,E.watchdog);signal.alarm(40)
                try:
                    q=interaction(x,f);assert q==interaction(x,changed(x,f))
                finally:signal.alarm(0)
                out[n]=[sig,q];allkeys[gr]=(sig,q)
            else:allkeys[gr]=(sig,None)
    s={'base_analytic_count':old['exp_rational_signatures'],'interaction_refined_analytic_count':len(set(allkeys.values())),'prior_polynomial_rational':old['previous_distinct_after_declared_clustering'],'combined_count':len(set(allkeys.values()))+old['previous_distinct_after_declared_clustering'],'tested_for_interaction':out}
    p=E.a.out.with_name('interaction-refinement.json');p.write_text(json.dumps(s,separators=(',',':'))+'\n');print(s)
if __name__=='__main__':main()
