#!/usr/bin/env python3
"""Conservative exact coordinate/support audit against the frozen prior ledger."""
from pathlib import Path
import argparse,json,gzip,hashlib,importlib.util
BASE=Path(__file__).resolve().parent

def read(p):
    p=Path(p);a=p.read_bytes();return json.loads(gzip.decompress(a)if p.suffix=='.gz' else a)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def audit(root):
    keys=['erk-accuracy-measures-structure-census/census-results.json.gz',
      'erk-accuracy-measures-gap-holdout/census-increment.json.gz',
      'erk-accuracy-analytic-structural-census/analytic-census.json.gz',
      'erk4-independent-signed-residual-holdout/structural-audit.json',
      'erk-accuracy-high-dimensional-holdout/structural-audit.json',
      'erk-accuracy-geometric-continuum-holdout/structural-audit.json',
      'erk-accuracy-measures-structure-census/census.py']
    spec=importlib.util.spec_from_file_location('prior_census',root/keys[-1]);c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
    roots,gap,ana,p4,hd,geo=[read(root/k)for k in keys[:-1]]
    old={}
    for r in roots['rows']+list(gap['additional'].values())+p4['rows']+hd['rows']+geo['rows']:
        if 'signature'in r:old.setdefault(r['signature'],[]).append(r['id'])
    for h,ids in ana['examples'].items():old.setdefault(h,[]).extend(ids)
    out=[]
    import sympy as s
    for m in read(BASE/'catalog.json'):
        d=m['dimension'];x=c.variables(d)
        def field(x):return [sum(s.Rational(a)*s.prod(x[i]for i in mon)for a,mon in row)for row in m['monomials']]
        f=field(x);kind,key,degree,rule=c.fp(x,f)
        # Independent state-label reversal, nonzero signed scales and a time scale.
        p=list(reversed(range(d)));r=[s.Rational((-1)**i*(i+1),i%3+1)for i in range(d)];tau=s.Rational(3,2)
        f1=field([x[p[i]]/r[p[i]]for i in range(d)]+[x[-1]/tau]);w=[None]*d
        for i,v in enumerate(f1):w[p[i]]=r[p[i]]*v/tau
        assert c.fp(x,w)==(kind,key,degree,rule)
        out.append(dict(id=m['id'],dimension=d,kind=kind,signature=key,degree=degree,rule=rule,coordinateReplay=True,oldCollisions=sorted(set(old.get(key,[]))),why=m['why']))
    new={r['signature']for r in out if not r['oldCollisions']}
    ans=dict(priorConservativeCount=geo['newConservativeTotal'],newSignatureCount=len(new),newConservativeTotal=geo['newConservativeTotal']+len(new),rows=out,sourceHashes={k:sha(root/k)for k in keys},scope='Frozen source/coordinate support ledger only; no arbitrary conjugacy or population independence claim. States and steps are nested, not counted separately.')
    return ans
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);o=a.parse_args();v=audit(o.source);(BASE/'structural-audit.json').write_text(json.dumps(v,indent=1,ensure_ascii=False)+'\n');print(json.dumps({k:v[k]for k in ('priorConservativeCount','newSignatureCount','newConservativeTotal')},indent=1));print([(r['id'],r['oldCollisions'])for r in v['rows']])
