#!/usr/bin/env python3
"""Along-flow principal coverage on cached reference solutions: no solves rerun.
Uses the benchmark's physical component metric and exact polynomial rows.
Float64 derivative contractions are independently checked at initial points."""
import argparse,gzip,json,sys,math,importlib.util
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import numpy as np
from coverage import *
HERE=Path(__file__).resolve().parent
PREVIOUS=next((d for d in (HERE.parent/'finite-step',HERE.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file()),None)
if PREVIOUS is None:raise RuntimeError('previous finite-step theory packet not found')
sys.path.insert(0,str(PREVIOUS))
from hierarchy import trees,fac,sym,branch
from jet_fingerprint import polynomial_rows,jet_rows,Q
def norm_gram(L,w=None,shape=False):
    # L shape time,state,tree. Normalize total amplitude without overflow.
    L=L/max(np.max(np.abs(L)),1e-300)
    if shape:
        n=np.linalg.norm(L,axis=(1,2));keep=n>0
        if not np.any(keep):return None
        L=L[keep]/n[keep,None,None]
        if w is not None:w=np.asarray(w)[keep]
    if w is not None:L=L*np.sqrt(w)[:,None,None]
    L=L.reshape(-1,L.shape[-1]);return form_matrix(L)
def trapezoid_weights(ts):
    ts=np.asarray(ts,float)
    assert len(ts)>=2 and all(ts[1:]>ts[:-1])
    w=np.zeros(len(ts));d=np.diff(ts)/2;w[:-1]+=d;w[1:]+=d
    return w
def jet_batch(rows,x):
    x=np.asarray(x,float);N,d=x.shape
    F=np.zeros((N,d));J=np.zeros((N,d,d));H=[]
    for i,row in enumerate(rows):
        h=[]
        for a,mon in row:
            c=float(a)
            if len(mon)==0:F[:,i]+=c
            elif len(mon)==1:
                j,=mon;F[:,i]+=c*x[:,j];J[:,i,j]+=c
            elif len(mon)==2:
                j,k=mon;F[:,i]+=c*x[:,j]*x[:,k]
                J[:,i,j]+=c*x[:,k];J[:,i,k]+=c*x[:,j];h.append((c,j,k))
            else:raise ValueError(mon)
        H.append(h)
    zero=np.zeros_like(F)
    @lru_cache(None)
    def D(t):
        if not t:return F
        if len(t)==1:return np.einsum('nij,nj->ni',J,D(t[0]),optimize=True)
        if len(t)==2:
            a,b=map(D,t);v=np.zeros_like(F)
            for i,row in enumerate(H):
                for c,j,k in row:v[:,i]+=c*(a[:,j]*b[:,k]+a[:,k]*b[:,j])
            return v
        return zero
    return D
def read_case(base,s):
    key=s['key'].replace('/','_').replace(' ','_')
    with gzip.open(base/'cache'/f'{key}.json.gz','rt') as f:x=np.array(json.load(f),float)
    h=float(Q(s['base_h']))/2
    assert abs((len(x)-1)*h-max(s['times']))<1e-10
    return np.arange(len(x))*h,x
def pilot(base):
    sys.path.insert(0,str(base));import tables,problems as P
    allp={p:{} for p in (5,6,7,8)};path_forms=[]
    rank_error=0.;grid_gap=0.
    for sp in P.specs:
        rows=polynomial_rows(sp,P)
        if rows is None:continue
        ts,x=read_case(base,sp);D=jet_batch(rows,x);sc=np.array([float(Q(s)) for s in sp.get('scale',[1]*sp['dim'])])
        truth=jet_rows(rows,tuple(Q(s) for s in sp['y0']))
        for p in allp:
            tree=trees(p+1);V=np.stack([D(t)/(fac(t)*sym(t))/sc for t in tree],axis=2)
            exact=np.array([[float(a)/(fac(t)*sym(t))/sc[k] for a,k in zip(truth(t),range(len(sc)))] for t in tree]).T
            diff=float(np.linalg.norm(V[0]-exact)/max(1e-300,np.linalg.norm(exact)));rank_error=max(rank_error,diff)
            assert diff<5e-11,(sp['key'],p,diff)
            Qi=form_matrix(V[0]);assert Qi is not None
            rec={'id':sp['key'],'family':sp['model'],'domain':sp['domain'],'initial':Qi}
            for label,T in zip(('short','long'),sp['times']):
                j=int(round(T/(ts[1]-ts[0])));k=ts[:j+1];W=V[:j+1];wt=trapezoid_weights(k)
                for suffix,shape in (('rms',False),('shape',True)):
                    Q1=norm_gram(W,wt,shape);assert Q1 is not None
                    rec[label+'_'+suffix]=Q1
                    # Mesh-coarsening check, a sampled quadrature convergence diagnostic only.
                    ii=np.unique(np.r_[np.arange(0,j+1,2),j]);Q2=norm_gram(W[ii],trapezoid_weights(k[ii]),shape)
                    gap=float(np.linalg.norm(Q1-Q2));grid_gap=max(grid_gap,gap);rec[label+'_'+suffix+'_coarse_gap']=gap
            allp[p][sp['key']]=rec
            if p==5:
                # Keep full normalized fine path for small grade, preserving every
                # reference grid shape, to test unseen local states rather than averages.
                for j,L in enumerate(V):
                    Q0=form_matrix(L)
                    if Q0 is not None:path_forms.append((sp['model'],sp['key'],float(ts[j]),Q0))
            del V
    print('Exact initial-state derivative replay max relative discrepancy',rank_error)
    print('Fine-vs-coarser integrated Gram max Frobenius gap',grid_gap)
    return allp,path_forms
def pack(allp,path_forms):
    res={}
    for p,pool in allp.items():
        recs=list(pool.values());rows=[];modes=('initial','short_rms','short_shape','long_rms','long_shape')
        for key in modes:
            v=[{**s,'Q':s[key]} for s in recs];res.setdefault(str(p),{})[key]=report(v)
        print('ORDER',p,'cases',len(recs),'families',len(set(x['family'] for x in recs)))
        for key in modes:
            out=res[str(p)][key]
            print(key,'Cvis/Cshape',*[round(v,6) for v in out['Cvis_Cshape']],'dual gaps',out['capacity_gaps'])
        for s in recs:
            rows.append({'id':s['id'],'family':s['family'],
                         'cosine_initial_vs_long_rms':compare(s['initial'],s['long_rms']),
                         'cosine_initial_vs_long_shape':compare(s['initial'],s['long_shape']),
                         'cosine_long_rms_vs_shape':compare(s['long_rms'],s['long_shape']),
                         'coarse_gaps':{m:s[m+'_coarse_gap'] for m in modes if m!='initial'}})
        res[str(p)]['local_vs_flow']=rows
        if p==5:
            for s in rows:print('  ',s['id'],*[round(s[k],5) for k in ('cosine_initial_vs_long_rms','cosine_initial_vs_long_shape','cosine_long_rms_vs_shape')])
    # For path-mode coverage, compute novelty of every monitored p5 state vs hull
    # of all initial states or hull of all integrated case summary forms.
    pool=list(allp[5].values());baselines={'initial':[s['initial'] for s in pool],'integrated':[s['long_rms'] for s in pool]}
    pathmax={}
    for key,base in baselines.items():
        mx={}
        for family,name,t,Q in path_forms:
            d,g=novelty(Q,base)
            if name not in mx or d>mx[name][0]:mx[name]=(d,t,g)
        pathmax[key]=mx
        print('p5 full path grid novelty vs',key,'hull')
        for k,v in sorted(mx.items(),key=lambda x:-x[1][0])[:10]:print('  ',k,v)
    # Weight-free full path hull. Compare nested grids, not duplicated
    # time points counted as independent observations.
    fine=[x[-1] for x in path_forms];coarse=[]
    byname=defaultdict(list)
    for row in path_forms:byname[row[1]].append(row[-1])
    for name,v in byname.items():
        coarse.extend(v[::2]+([v[-1]] if (len(v)-1)%2 else []))
    res['p5_full_path_capacity']={'fine':capacity_large(fine),'coarse':capacity_large(coarse),
                                  'fine_count':len(fine),'coarse_count':len(coarse)}
    print('p5 full path capacities',res['p5_full_path_capacity'])
    # Estimate coarse-to-fine path hull distance at the worst candidate
    # according to rigorous nearest-same-trajectory upper bounds. Compute
    # projections for those candidates against the *entire* coarse hull.
    X=flattened(coarse);mx=0.;checks=[]
    for name,v in byname.items():
        candidates=[(float(min(np.linalg.norm(v[i]-v[i-1]),np.linalg.norm(v[i]-v[i+1]))),i)
                    for i in range(1,len(v)-1,2)]
        if candidates:
            ub,j=max(candidates);mx=max(mx,ub)
            d,g,k=column_projection(X,v[j].ravel());checks.append([name,ub,math.sqrt(d),g,k])
    res['p5_coarse_path_checks']={'worst_nearest_upper_bound':mx,'per_case_worst_nearest_sample':checks}
    print('p5 coarse path uncertainty bounds',res['p5_coarse_path_checks'])
    res['p5_path_grid_novelty_maxima']=pathmax
    return res
def main(base):
    allp,path_forms=pilot(base);receipt=pack(allp,path_forms)
    Path('coverage-results.json').write_text(json.dumps(receipt,sort_keys=True,indent=1)+'\n')
    # Save compact shape forms to allow reanalysis independent of caches.
    out={f'p{p}/{key}/{name}':rec[key] for p,pool in allp.items() for name,rec in pool.items()
         for key in ('initial','short_rms','short_shape','long_rms','long_shape')}
    np.savez_compressed('path-grams.npz',**out)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
