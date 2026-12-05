#!/usr/bin/env python3
"""Removal of whole application domains / tableau pedigrees; no fitting."""
from pathlib import Path
import sys,json,itertools
from collections import defaultdict
from norms_compare import *
def observation_rows(ms,frames,disj):
    out=[]
    for label,loss in frames:
        for n,m,k in pairset(ms,disj):
            if n not in loss or m not in loss:continue
            s=sign(rounded(loss[n])-rounded(loss[m]))
            if not s:continue
            scores={q:(1+s*sign(ms[n]['m'][q]-ms[m]['m'][q]))/2 for q in ('relativeMax','symL2','recursiveRMS')}
            out.append((label+(k,),set(ms[n]['parents'])|set(ms[m]['parents']),scores))
    return out
def agg(obs):
    return {q:nested([(k,v[q])for k,_,v in obs])for q in ('relativeMax','symL2','recursiveRMS')}if obs else None
def compare(obs,di,parents):
    ds=sorted(set(k[di]for k,_,_ in obs));rv={n:agg([v for v in obs if v[0][di]!=n])for n in ds};sp={n:agg([v for v in obs if v[0][di]==n])for n in ds}
    anc={n:agg([x for x in obs if n not in x[1]])for n in parents}
    def dif(rows,key):
        q=[x['recursiveRMS']-x[key]for x in rows if x is not None]
        return [min(q),max(q)]if q else None
    res={'full':agg(obs),'n_domains':len(ds),'n_parent_groups':len(parents),'domain_removed_rrt_minus_max':dif(rv.values(),'relativeMax'),'domain_removed_rrt_minus_symL2':dif(rv.values(),'symL2'),
         'parent_removed_rrt_minus_max':dif(anc.values(),'relativeMax'),'parent_removed_rrt_minus_symL2':dif(anc.values(),'symL2'),
         'domain_count_rrt_gt_max':sum(x['recursiveRMS']>x['relativeMax']for x in sp.values()),
         'domain_count_rrt_gt_symL2':sum(x['recursiveRMS']>x['symL2']for x in sp.values()),
         'per_domain':sp}
    return res
def main(base,atlas,factor):
    M=make_methods(base,atlas,factor);out={}
    for g,ms in M.items():
        p=next(iter(ms.values()))['p'];dad=set.union(*(set(v['parents'])for v in ms.values()))
        ismix=g.startswith('mixture@');issix=g.startswith('six@')
        if ismix:frames=actual_pedigree(factor,atlas,g.split('@')[1])
        elif issix:frames=actual_matched(atlas,g.split('@')[1])
        else:frames=actual_named(atlas,p)
        obs=observation_rows(ms,frames,not issix)
        if not obs:continue
        r=compare(obs,int(ismix),dad);out[g]=r
        print(g,{k:v for k,v in r.items()if k!='per_domain'},flush=True)
    (H/'holdout-results.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main(*(Path(s).resolve()for s in sys.argv[1:4]))
