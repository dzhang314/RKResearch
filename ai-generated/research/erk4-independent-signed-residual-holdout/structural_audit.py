#!/usr/bin/env python3
"""Conservative increment to the published 234-template support census.
No extra numerical experiments and no superficial count of mesh/parameter variants.
Only compare within the already declared exact symbolic grammar.
"""
from pathlib import Path
import json,gzip,sys,signal,os,argparse,collections
B=Path(__file__).resolve().parent;W=Path(os.environ.get('RK_WORKSPACE',str(B.parents[1]))).resolve()
BR=W/'rk-accuracy-benchmark-lane'
p=argparse.ArgumentParser()
p.add_argument('--census-dir',type=Path,default=BR/'census')
p.add_argument('--analytic-dir',type=Path,default=BR/'analytic_census')
p.add_argument('--increment',type=Path,default=BR/'gaps'/'census-increment.json')
p.add_argument('--output',type=Path,default=B/'structural-audit.json')
a=p.parse_args()
sys.path[:0]=list(map(str,(a.census_dir,a.analytic_dir)))
import census as C
# The published executable uses its CLI at import; no source edits.
argv=sys.argv;sys.argv=['exp_census.py','--census',str(a.census_dir),'--gaps',str(a.increment.parent),
      '--application','.', '--trajectory','.', '--wheel','.']
import exp_census as E
sys.argv=argv
old=C.readj(a.census_dir/'census-results.json.gz')['rows']+list(C.readj(a.increment)['additional'].values())
oldp=collections.defaultdict(list)
for r in old:
    if 'signature'in r:oldp[r['signature']].append(r['id'])
analytic=C.readj(a.analytic_dir/'analytic-census.json.gz')
olde=analytic['examples']
def changed(x,f):
    d=len(f);p=list(reversed(range(d)));q=tuple(C.sp.Rational((j%3)+1,1+(j%2))*(-1 if j%3==1 else 1)for j in range(d));c=C.sp.Rational(3,2)
    repl={x[oi]:x[j]/q[j]for j,oi in enumerate(p)};repl[x[-1]]=x[-1]/c
    return [q[j]*f[oi].xreplace(repl)/c for j,oi in enumerate(p)]
def alarm(s,f):raise C.Unresolved('symbolic evaluation time guard')
r=[];new=collections.defaultdict(list)
for z in C.readj(B/'catalog.json'):
    rec={k:z[k]for k in ('id','domain','subtype','why')};signal.signal(signal.SIGALRM,alarm);signal.alarm(30)
    try:
        x,f=C.atlas(z)
        try:
            k,h,degree,rule=C.fp(x,f)
            assert C.fp(x,changed(x,f))[:2]==(k,h)
            rec.update(kind=k,signature=h,degree=degree,rule=rule,oldCollisions=oldp.get(h,[]),coordinateReplay=True)
        except C.Unresolved:
            h,canonical,num=E.symbolic(x,f)
            j,_,n2=E.symbolic(x,changed(x,f));assert h==j
            rec.update(kind='analytic',signature=h,oldCollisions=olde.get(h,[]),coordinateReplay=True,numericAudit=max(num,n2))
        new[rec['signature']].append(z['id'])
    except (C.Unresolved,TypeError,ValueError,KeyError,NotImplementedError,AttributeError)as er:
        rec.update(kind='unclassified',reason=str(er))
    finally:signal.alarm(0)
    print(rec['id'],rec.get('kind'),rec.get('signature'),rec.get('oldCollisions'),rec.get('reason'),flush=True);r.append(rec)
increment=len({z['signature']for z in r if 'signature'in z and not z['oldCollisions']})
out=dict(previousCensus=analytic['combined_distinct'],testedFormulations=len(r),newSupportTemplates=increment,
         unclassified=[z['id']for z in r if 'signature'not in z],crossNewCollisions={k:v for k,v in new.items()if len(v)>1},
         newConservativeTotal=analytic['combined_distinct']+increment,rows=r)
a.output.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print('New conservative grammar templates',increment,'total',out['newConservativeTotal'],flush=True)
