#!/usr/bin/env python3
"""Geometric principal-error transfer, no fit to observed trajectory errors.
Tests unanimous/conservative and projection-margin ranking certificates
on the actual rational tableau inventory using held-out problem families."""
from pathlib import Path
import sys,math,json,itertools
import numpy as np
from coverage import projection
HERE=Path(__file__).resolve().parent
PREVIOUS=next((d for d in (HERE.parent/'finite-step',HERE.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file()),None)
if PREVIOUS is None:raise RuntimeError('previous finite-step theory packet not found')
sys.path.insert(0,str(PREVIOUS))
from hierarchy import trees,weights,fac
def main(base,atlas=None):
    atlas=base/'structure_atlas' if atlas is None else atlas
    sys.path.insert(0,str(base));import tables
    defs=json.loads((atlas/'catalog.json').read_text());inv=tables.load()
    allq=np.load('atlas-grams.npz');count={}
    for p in (5,8):
        methods=[(n,d) for n,d in inv.items() if d['p']==p];rr=[]
        for n,d in methods:
            w=weights(d['tab']);rr.append([float(fac(t)*w(t)-1) for t in trees(p+1)])
        R=np.array(rr);P=np.array([np.outer(r,r) for r in R]).reshape(len(R),-1)
        pairs=[(i,j) for i,j in itertools.combinations(range(len(R)),2) if methods[i][1]['family']!=methods[j][1]['family']]
        nn=np.linalg.norm(np.array([P[i]-P[j] for i,j in pairs]),axis=1)
        cases=[]
        for sp in defs:
            for reg in ('','/1'):
                key=f'p{p}/{sp["id"]}{reg}'
                if key in allq.files:cases.append((sp['id']+reg,sp['duplicate_group'],sp['domain'],allq[key].ravel()))
        X=np.array([v[3] for v in cases]);actual=X@P.T
        for mode in (1,2):
            tot=ok=cert=certok=unanim=unanimok=tie=0;err_max=0.;dmax=0.
            for k,ca in enumerate(cases):
                ii=[i for i,rr in enumerate(cases) if rr[mode]!=ca[mode]]
                d2,g,w=projection(X[ii],X[k]);dd=math.sqrt(d2);pr=w@X[ii];pred=P@pr
                dmax=max(dmax,dd);err_max=max(err_max,g)
                diff=np.array([pred[i]-pred[j] for i,j in pairs]);true=np.array([actual[k,i]-actual[k,j] for i,j in pairs])
                # Error bound on signed pair margin. Float calculations must
                # satisfy it within a generous numerical error, no threshold fit.
                assert np.all(np.abs(diff-true)<=dd*nn+1e-8*(1+nn))
                margins=dd*nn
                for r,(i,j) in enumerate(pairs):
                    eps=1e-10*(abs(actual[k,i])+abs(actual[k,j])+1e-100)
                    if abs(true[r])<=eps:tie+=1;continue
                    if abs(diff[r])>eps:
                        tot+=1;ok+=int(diff[r]*true[r]>0)
                    if abs(diff[r])>margins[r]+10*eps:
                        cert+=1;certok+=int(diff[r]*true[r]>0)
                    vals=actual[ii,i]-actual[ii,j]
                    s=1 if min(vals)>margins[r]+10*eps else (-1 if max(vals)<-margins[r]-10*eps else 0)
                    if s:unanim+=1;unanimok+=int(s*true[r]>0)
            assert certok==cert and unanimok==unanim
            rec=dict(count=tot,correct=ok,projection_certificate=cert,unanimous_certificate=unanim,observed_ties=tie,max_delta=dmax,max_dual_gap=err_max)
            count[f'p{p}_'+('family' if mode==1 else 'domain')]=rec;print(p,'family' if mode==1 else 'domain',rec,flush=True)
    (HERE/'transfer-results.json').write_text(json.dumps(count,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None)
