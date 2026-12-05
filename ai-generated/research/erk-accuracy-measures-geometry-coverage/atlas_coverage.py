#!/usr/bin/env python3
"""Coverage on independent scalar-expression atlas and replay against
its univariate high-precision Taylor coefficients. No method trajectory reruns."""
from pathlib import Path
from fractions import Fraction as F
import sys,math,json,hashlib,argparse
import numpy as np
import gmpy2 as G
from multijet import compile_case,derivatives,sanity
from coverage import *
HERE=Path(__file__).resolve().parent
PREVIOUS=next((d for d in (HERE.parent/'finite-step',HERE.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file()),None)
if PREVIOUS is None:raise RuntimeError('previous finite-step theory packet not found')
sys.path.insert(0,str(PREVIOUS))
from hierarchy import trees,fac,sym,branch
def taylor_coefficients(sp,jet,x,t,pmax):
    with G.context(precision=192):
        f=jet.compile_model(sp);y=[[G.mpfr(v)] for v in x];tt=G.mpfr(t)
        for k in range(pmax+1):
            tj=jet.J([tt]+([1]+[0]*(k-1) if k else []));v=f(tj,[jet.J(z) for z in y])
            for i,z in enumerate(v):
                q=z.a[k] if isinstance(z,jet.J) else (z if not k else 0)
                y[i].append(G.mpfr(q)/(k+1))
        return np.array(y,float).T
def initial_forms(catalog,jet,p_orders,states=None):
    maxerror=0.;forms={p:[] for p in p_orders};valid=[]
    for sp in catalog:
        field,clock=compile_case(sp)
        with G.context(precision=192):
            Y=[jet.num(v) for v in sp['x0']]
            xyz=[(G.mpfr(0),Y)]
            if states is not None:
                rec=states[sp["id"]]
                xyz=[(G.mpfr(t),[G.mpfr(a) for a in xx]) for t,xx in zip(rec["t"],rec["x"])]
                assert max(abs(a-b) for a,b in zip(xyz[0][1],Y))<G.mpfr(2)**-185*(1+max(map(abs,Y)))
        # Benchmark's second state if available can be passed later; initial
        # state fingerprints are independently checked against all Taylor grades.
        for reg,(t,x) in enumerate(xyz):
            yy=np.array(x+([t] if clock else []),float);D=derivatives(field,yy)
            ref=taylor_coefficients(sp,jet,x,t,max(p_orders)+1)
            errs={}
            for p in p_orders:
                ts=trees(p+1);L=np.array([D(t)[:len(x)]/(fac(t)*sym(t)) for t in ts]).T
                err=float(np.linalg.norm(L.sum(axis=1)-ref[p+1])/(np.linalg.norm(L,axis=0).sum()+np.linalg.norm(ref[p+1])+1e-300))
                errs[p]=err;maxerror=max(maxerror,err)
                if err>3e-10:raise AssertionError((sp['id'],p,err))
                q=form_matrix(L)
                if q is not None:
                    forms[p].append(dict(id=sp['id']+('' if reg==0 else '/'+str(reg)),family=sp['duplicate_group'],domain=sp['domain'],subtype=sp['subtype'],regime=reg,Q=q,L=L,trace=float(np.sum(L*L))))
            valid.append([sp['id'],reg,errs])
        print('jet',sp['id'], max(errs.values()),flush=True)
    return forms,valid,maxerror
def greedy(base,forms):
    # Full p5 atlas family sequence, choosing maximum hull gap. Never claim
    # selected order is a population frequency or a global minimum cover.
    remain=list(forms);selected=[];receipts=[]
    while remain:
        best=None
        for i,r in enumerate(remain):
            d,g=novelty(r['Q'],base)
            candidate=(d,r['family'],i,g)
            if best is None or candidate[0]>best[0]:best=candidate
        d,f,i,g=best
        receipts.append((f,remain[i]['id'],d,g))
        selected.extend(r['id'] for r in remain if r['family']==f)
        base=base+[r['Q'] for r in remain if r['family']==f]
        remain=[r for r in remain if r['family']!=f]
    return receipts
def main():
    p=argparse.ArgumentParser();p.add_argument('atlas',type=Path);p.add_argument('--orders',nargs='*',type=int,default=[5,8]);arg=p.parse_args()
    atlas=arg.atlas.resolve();sys.path.insert(0,str(atlas));import jet
    raw=(atlas/'catalog.json').read_bytes();data=json.loads(raw);print('input atlas cases',len(data),'hash',hashlib.sha256(raw).hexdigest(),flush=True)
    rawstates=(atlas/'states.json').read_bytes() if (atlas/'states.json').is_file() else None
    states=json.loads(rawstates) if rawstates else None
    sanity();forms,valid,maxerr=initial_forms(data,jet,arg.orders,states)
    results={'input_hash':hashlib.sha256(raw).hexdigest(),'states_hash':hashlib.sha256(rawstates).hexdigest() if rawstates else None,'valid':valid,'max_jet_error':maxerr,'scores':{}}
    print('max relative Taylor coefficient replay discrepancy',maxerr,flush=True)
    for p0,v in forms.items():
        # Keep high-order forms as optional generated evidence; initial
        # coverage summary over many families is most efficient at grade six.
        vals,gaps=capacity([x['Q'] for x in v]);print('order',p0,'visible forms',len(v),'Cvis/Cshape',vals,'dual gaps',gaps,flush=True)
        rr={'Cvis_Cshape':vals,'gaps':gaps,'nonzero':len(v)}
        initial=[x for x in v if x['regime']==0];second=[x for x in v if x['regime']==1]
        old=np.load('path-grams.npz');base=[old[k] for k in old.files if k.startswith(f'p{p0}/initial/')]
        i0=capacity([x['Q'] for x in initial]);rr['initial_capacity']=i0
        rr['union_old_initial_capacity']=capacity(base+[x['Q'] for x in v])
        print('order',p0,'initial',i0,'union old+atlas',rr['union_old_initial_capacity'],flush=True)
        if second:
            lookup={x['id']:x['Q'] for x in initial}
            cos=[(x['id'],compare(x['Q'],lookup[x['id'].rsplit('/',1)[0]])) for x in second]
            rr['state_cosines']=cos;rr['second_capacity']=capacity([x['Q'] for x in second])
            print('order',p0,'second state',rr['second_capacity'],'initial-second cosine range',min(z[1] for z in cos),float(np.median([z[1] for z in cos])),max(z[1] for z in cos),flush=True)
        if p0==5:
            rr.update(report(v))
            if second:rr['second_novelty_vs_all_initial']=[(x['id'],*novelty(x['Q'],[y['Q'] for y in initial])) for x in second]
            distances=[(x['id'],x['family'],*novelty(x['Q'],base)) for x in v]
            rr['vs_old_initial_hull']=distances
            # Prioritize a family's larger regime gap, add all states together.
            rr['greedy_families']=greedy(base,v)
            print('old initial hull top new family distances', sorted(distances,key=lambda x:-x[2])[:12])
            print('greedy family priority first 12',rr['greedy_families'][:12])
        results['scores'][str(p0)]=rr
    (Path('atlas-coverage.json')).write_text(json.dumps(results,sort_keys=True,indent=1)+'\n')
    np.savez_compressed('atlas-grams.npz',**{f'p{p}/{x["id"]}':x['Q'] for p,ss in forms.items() for x in ss})
if __name__=='__main__':main()
