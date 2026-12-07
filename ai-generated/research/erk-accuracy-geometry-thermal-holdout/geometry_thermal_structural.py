#!/usr/bin/env python3
"""Frozen rational/analytic structural ledger, no second count for binary chart."""
import sys,importlib.util,json,argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk-accuracy-analytic-nonpolynomial-holdout'))
import analytic_program as AP
import geometry_thermal_models as M
def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);z=importlib.util.module_from_spec(s);s.loader.exec_module(z);return z
def audit(root):
    base=root/'erk-accuracy-analytic-structural-census';cdir=root/'erk-accuracy-measures-structure-census';old={}
    args=sys.argv[:];paths=sys.path[:]
    try:
        sys.argv=['audit','--census',str(cdir),'--gaps',str(root/'erk-accuracy-measures-gap-holdout'),
          '--application',str(root/'erk-accuracy-measures-application-atlas'),'--trajectory','/nonexistent','--wheel','/nonexistent']
        E=load('exp_census',base/'exp_census.py');sys.modules['exp_census']=E;A=load('analytic_audit',base/'analytic_audit.py');C=E.C
        rows=AP.read(cdir/'census-results.json.gz')['rows']+list(AP.read(root/'erk-accuracy-measures-gap-holdout'/'census-increment.json.gz')['additional'].values())
        for n in ('erk4-independent-signed-residual-holdout','erk-accuracy-high-dimensional-holdout','erk-accuracy-geometric-continuum-holdout','erk-accuracy-memory-electrodiffusion-holdout'):
            rows+=AP.read(root/n/'structural-audit.json')['rows']
        hh=AP.read(root/'erk-accuracy-removable-analytic-rhs'/'expected-structural.json')
        prior=AP.read(root/'erk-accuracy-diffusion-kinetic-game-holdout'/'expected-structural.json')
        rows+=AP.read(root/'erk-accuracy-stiff-similarity-curvature-holdout'/'expected-structural.json')['rows']
        rows+=AP.read(root/'erk-accuracy-analytic-nonpolynomial-holdout'/'expected-audits.json')['structural-audit']['rows']
        rows+=AP.read(root/'erk-accuracy-transport-chart-holdout'/'expected-structural.json')['rows']+hh['rows']+prior['rows']
        for r in rows:
            if 'signature'in r:old.setdefault(r['signature'],[]).append(r['id'])
        for k,v in AP.read(base/'analytic-census.json.gz')['examples'].items():old.setdefault(k,[]).extend(v)
        out=[];fresh=set()
        def signature(x,f):
            try:k,key,d,r=C.fp(x,f);return k,key,d,r
            except C.Unresolved:
                key,can,e=E.symbolic(x,f);return 'analytic',key,None,'frozen affine-exponential grammar'
        for m in M.generate():
            x=tuple(E.sp.symbols(m['variables']))+(E.sp.Symbol('t'),);f=[E.sp.sympify(v,locals={str(z):z for z in x})for v in m['equations']]
            related=m['id']!=m['duplicate_group'];baseRow=dict(id=m['id'],duplicateGroup=m['duplicate_group'],related=related)
            try:
                k,h,d,r=signature(x,f);assert signature(x,A.changed(x,f))==(k,h,d,r)
                collisions=sorted(set(old.get(h,[])));credit=not related and not collisions and h not in fresh
                if credit:fresh.add(h)
                out.append(dict(**baseRow,status='accepted',kind=k,signature=h,degree=d,rule=r,coordinateReplay=True,oldCollisions=collisions,credit=credit))
            except (C.Unresolved,TypeError,ValueError,KeyError,ZeroDivisionError,AttributeError,NotImplementedError)as e:
                out.append(dict(**baseRow,status='unresolved',reason=str(e),credit=False))
        return dict(priorConservativeCount=prior['newConservativeTotal'],newAcceptedSignatures=len(fresh),newConservativeTotal=prior['newConservativeTotal']+len(fresh),
          rows=out,newMechanisms=3,relatedFormulations=1,scope='Frozen structure-signature ledger, not population or arbitrary coordinate-conjugacy classification. All states nested; no coordinate or mesh credit.')
    finally:
        sys.argv[:]=args;sys.path[:]=paths
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');args=a.parse_args()
    z=audit(args.source.resolve());print(json.dumps(z,ensure_ascii=False,separators=(',',':')))
    if args.write:raise RuntimeError('write mode intentionally omitted; source prints receipt')
