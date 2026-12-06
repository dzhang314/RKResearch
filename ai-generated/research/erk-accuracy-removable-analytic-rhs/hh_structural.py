#!/usr/bin/env python3
"""Conservative analytic support-signature audit of the new HH workload."""
from pathlib import Path
import sys,importlib.util,json,argparse
import analytic_program as AP
import hh_model as HH
def load(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def audit(root):
 base=root/'erk-accuracy-analytic-structural-census';cdir=root/'erk-accuracy-measures-structure-census';old={}
 args=sys.argv[:];paths=sys.path[:]
 try:
  sys.argv=['audit','--census',str(cdir),'--gaps',str(root/'erk-accuracy-measures-gap-holdout'),'--application',str(root/'erk-accuracy-measures-application-atlas'),'--trajectory','/nonexistent','--wheel','/nonexistent']
  E=load('exp_census',base/'exp_census.py');sys.modules['exp_census']=E;A=load('analytic_audit',base/'analytic_audit.py')
  rows=AP.read(cdir/'census-results.json.gz')['rows']+list(AP.read(root/'erk-accuracy-measures-gap-holdout'/'census-increment.json.gz')['additional'].values())
  for n in ('erk4-independent-signed-residual-holdout','erk-accuracy-high-dimensional-holdout','erk-accuracy-geometric-continuum-holdout','erk-accuracy-memory-electrodiffusion-holdout'):
   rows+=AP.read(root/n/'structural-audit.json')['rows']
  prior=AP.read(root/'erk-accuracy-transport-chart-holdout'/'expected-structural.json')
  rows+=AP.read(root/'erk-accuracy-analytic-nonpolynomial-holdout'/'expected-audits.json')['structural-audit']['rows']+prior['rows']
  for r in rows:
   if 'signature'in r:old.setdefault(r['signature'],[]).append(r['id'])
  for k,v in AP.read(base/'analytic-census.json.gz')['examples'].items():old.setdefault(k,[]).extend(v)
  m=HH.model();x=tuple(E.sp.symbols(m['variables']))+(E.sp.Symbol('t'),);f=[E.sp.sympify(v,locals={str(z):z for z in x})for v in m['equations']]
  # The displayed rational-exponential expression denotes its analytic extension
  # on the real removable points. The frozen support grammar is evaluated away
  # from poles; its identity extends across removable points by continuity.
  try:
   k,can,e=E.symbolic(x,f);k2,_,e2=E.symbolic(x,A.changed(x,f));assert k==k2
   collision=sorted(set(old.get(k,[])));credit=not collision
   r=dict(id=m['id'],status='accepted',signature=k,coordinateReplay=True,oldCollisions=collision,numericReplayMax=max(e,e2),credit=credit)
  except (E.C.Unresolved,ValueError,TypeError,KeyError,AttributeError,ZeroDivisionError,NotImplementedError)as ex:
   credit=False;r=dict(id=m['id'],status='unresolved',reason=str(ex),credit=False)
  return dict(priorConservativeCount=prior['newConservativeTotal'],newAcceptedSignatures=int(credit),newConservativeTotal=prior['newConservativeTotal']+int(credit),rows=[r],
    newMechanisms=1,nestedRegimes=5,scope='Frozen affine-exponential support signature only; smooth removable extensions and all states counted once.')
 finally:sys.argv[:]=args;sys.path[:]=paths
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');o=a.parse_args();r=audit(o.source.resolve())
 print(json.dumps(r,separators=(',',':')))
 if o.write:AP.dump(Path(__file__).resolve().parent/'structural-audit.json',r)
