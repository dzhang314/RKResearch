"""Separate rooted-tree coefficient normalization from norm (never change both at once)."""
from pathlib import Path
from functools import cache
from collections import defaultdict
import argparse,sys,json,gzip,math,itertools
import numpy as np
import gmpy2 as G
from scorecard_magnitude import Design,bw,earth_models,spatial_models,loadg

NORMS=[a+b for a in ('conventional','relative') for b in ('L1','L2','Linf')]
def scores(tab,p):
    A,b=tab;ss=len(b)
    @cache
    def phi(t):
        if not t:return [G.mpq(1)]*ss
        x=[]
        for u in t:
            v=phi(u);x.append([sum(a*y for a,y in zip(row,v)) for row in A])
        return [math.prod(z) for z in zip(*x)]
    d=[sum(a*x for a,x in zip(b,phi(t)))-G.mpq(1,T.fac(t)) for t in T.trees(p+1)]
    q={ 'conventional':[v/T.sym(t) for v,t in zip(d,T.trees(p+1))],
        'relative':[v*T.fac(t) for v,t in zip(d,T.trees(p+1))]}
    out={};exact={}
    for key,z in q.items():
        s0=sum(map(abs,z));s2=sum(v*v for v in z);ss=max(map(abs,z));k1=key+'L1';k2=key+'L2';k3=key+'Linf'
        out.update({k1:float(s0),k2:math.sqrt(float(s2)),k3:float(ss)})
        exact.update({k1:str(s0),k2+'Squared':str(s2),k3:str(ss)})
    return out,exact

def rankskill(y,p,w):
    y,p=np.broadcast_arrays(y,p);v=np.isfinite(y)&np.isfinite(p)&(y!=0)
    z=w*v;return float(np.sum(z*(1+np.sign(y)*np.sign(p))/2)/z.sum()) if z.sum() else None

def ordinary(OP):
    methods={m:z for m,z in T.load().items() if z['p']==5 and z['group']=='published'}
    st={};exact={};base={}
    for m,v in methods.items():
        s,e=scores(v['tab'],5);exact[m]=e;base[m]={'family':v['family']}
        for q in (11,24,53):st[m,q]=s.copy()
    models=[];raw={}
    def ingest(src,meta,rr):
        for sp in meta:
            if sp['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer'):models.append(dict(sp,study=src))
        for r in rr['data']:raw[tuple(r[:3])]=r
    ingest('earth',earth_models,loadg(OP.earth));ingest('spatial',spatial_models,loadg(OP.spatial));ingest('atlas',json.loads((OP.atlas_dir/'catalog.json').read_text()),loadg(OP.atlas_dir/'aggregates.json.gz'))
    D=Design(models,list(methods),base,st,(53,),('median-4',));E=D.values(lambda k,m,q,h:raw[k,m,q][4]);Y,counts=D.targets(E);res={}
    for n in NORMS:
        p=D.raw_ratio(n);z=D.detail(Y,p);z['rankConcordance']=rankskill(Y,p,D.W)
        src={s:rankskill(Y,p,D.W*np.array([k[0]==s for k in D.keys])[:,None,None,None]) for s in set(k[0] for k in D.keys)}
        z['rankBySource']=src
        z['heldSourceFit']=D.fit(Y,D.features([n],'log'),0)['skill'];z['heldDomainFit']=D.fit(Y,D.features([n],'log'),1)['skill']
        res[n]=z
        print(n,round(z['skill'],5),round(z['rankConcordance'],5),round(z['heldSourceFit'],5),round(z['heldDomainFit'],5),flush=True)
    return {'models':len(models),'methods':len(methods),'exactNorms':exact,'counts':counts,'results':res}

def pair_assessment(records,score_table):
    # One physical equation, one state-step condition, one family-set pair.
    # These rows are not claimed independent; nesting gives all strata equal weight.
    k=[r[0] for r in records];w=bw(k);y=np.array([r[3] for r in records],float);ans={}
    assert np.all(np.isfinite(y))
    for n in NORMS:
        p=np.array([math.log(score_table[r[1]][n]/score_table[r[2]][n]) for r in records])
        a=float(np.sum(w*y*y));e=float(np.sum(w*(y-p)**2));st=(y!=0)
        v={'R2':1-e/a if a else None,'rankConcordance':float(np.sum(w*st*(1+np.sign(y)*np.sign(p))/2)/np.sum(w*st)) if np.any(st) else None}
        # Model and subtype deletions for sensitivity.
        vv=[];rr=[]
        for dom in sorted({r[0][1] for r in records}):
            keep=np.array([r[0][1]!=dom for r in records],bool);w0=bw([r[0] for r,z in zip(records,keep) if z]);t=y[keep];pp=p[keep];s0=t!=0
            v0=np.sum(w0*t*t);vv.append(float(1-np.sum(w0*(t-pp)**2)/v0));rr.append(float(np.sum(w0*s0*(1+np.sign(t)*np.sign(pp))/2)/np.sum(w0*s0)))
        v['leaveDomainR2']=[min(vv),max(vv)];v['leaveDomainRank']=[min(rr),max(rr)];ans[n]=v
    return {'models':len(set(r[0][4] for r in records)),'familyPairLabels':len(set(r[0][5] for r in records)), 'conditionalPairs':len(records),'results':ans}

def pedigree(OP):
    methods=T.load();obs=loadg(OP.pedigree_observations);meta={}
    if OP.pedigree_results:
        spec=json.loads(OP.pedigree_results.read_text())
    else:
        # Reconstruct the identical seven conventional-parent convex mixtures
        # from the exact parent tables, without repeating their physical ODE solves.
        def linear(tab):
            A,b=tab;v=[G.mpq(1)]*len(b);p=[G.mpq(1)]
            for _ in b:
                p.append(sum(a*x for a,x in zip(b,v)));v=[sum(a*x for a,x in zip(row,v)) for row in A]
            while not p[-1]:p.pop()
            return p
        pool={m:(linear(z['tab'])+[G.mpq(0)]*7) for m,z in methods.items() if z['group']=='published' and z['p']==5 and len(linear(z['tab']))<=7}
        spec={'mixtures':{}}
        for alpha in ('1/720','1/800'):
            a=G.mpq(alpha)
            for m,pol in pool.items():
                u=pol[6]
                if u==a:spec['mixtures'][alpha+'@'+m]={'fractions':{m:'1'}}
                for n,other in pool.items():
                    v=other[6]
                    if u<a<v:
                        th=(v-a)/(v-u)
                        spec['mixtures'][alpha+'@'+m+' + '+n]={'fractions':{m:str(th),n:str(1-th)}}
    for src,model in [('earth',earth_models),('atlas',json.loads((OP.atlas_dir/'catalog.json').read_text()))]:
        for a in model:meta[a['id']]=(src,a.get('broad_domain',a['domain']),a['subtype'],a['duplicate_group'],a['id'])
    res={}
    for alpha in ('1/720','1/800'):
        score_table={};families={};normExact={}
        for k,v in spec['mixtures'].items():
            a,m=k.split('@',1)
            if a!=alpha:continue
            ww={x:G.mpq(q) for x,q in v['fractions'].items()}
            tab=T.assemble([(methods[x]['tab'],q) for x,q in ww.items()])
            sc,sx=scores(tab,5);score_table[m]=sc;normExact[m]=sx;families[m]=set(methods[x]['family'] for x in ww)
        records=[]
        for c,val in obs.items():
            for r in val.values():
                if r['target']!=alpha or r['identical']:continue
                e=r['errors']
                for m,n in itertools.combinations(score_table,2):
                    if families[m]&families[n]:continue
                    if min(e[m],e[n])<=0:continue
                    ff=tuple(sorted((tuple(sorted(families[m])),tuple(sorted(families[n])))))
                    k=meta[c]+(ff,r['reg'],r['div'])
                    records.append((k,m,n,math.log(e[m]/e[n])))
        res[alpha]=pair_assessment(records,score_table);res[alpha]['exactNorms']=normExact
        print('pedigree',alpha,{n:(round(v['R2'],5),round(v['rankConcordance'],5)) for n,v in res[alpha]['results'].items()},flush=True)
    return res

def constructed(OP):
    from matched import tableau
    raw=loadg(OP.matched_individual);info=loadg(OP.atlas_dir/'matched-polynomials.json.gz');catalog=json.loads((OP.atlas_dir/'catalog.json').read_text())
    meta={s['id']:('atlas',s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group'],s['id']) for s in catalog if s['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer')}
    res={}
    for ix,alpha in enumerate(raw['alphas']):
        score_table={};normExact={}
        for u in raw['u']:
            sc,sx=scores(tableau(G.mpq(u),G.mpq(alpha)),5);score_table[u]=sc;normExact[u]=sx
        records=[]
        for c,rs in raw['observations'].items():
            if c not in meta:continue
            ident={(r[0],r[1],r[2]):r[4] for r in info['data'][c]['spread']}
            for reg,div,ee in rs:
                if ident[reg,div,alpha]:continue
                for i,j in itertools.combinations(range(len(raw['u'])),2):
                    e=ee[ix]
                    if min(e[i],e[j])<=0:continue
                    m,n=raw['u'][i],raw['u'][j]
                    # Pair labels are parameter choices within ONE construction, not independent families.
                    k=meta[c]+((m,n),reg,div)
                    records.append((k,m,n,math.log(e[i]/e[j])))
        res[alpha]=pair_assessment(records,score_table);res[alpha]['exactNorms']=normExact
        print('constructed',alpha,{n:(round(v['R2'],5),round(v['rankConcordance'],5)) for n,v in res[alpha]['results'].items()},flush=True)
    return res

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--atlas-dir',type=Path,required=True);p.add_argument('--earth',type=Path,required=True);p.add_argument('--spatial',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--ordinary-only',action='store_true');p.add_argument('--pedigree-results',type=Path);p.add_argument('--pedigree-observations',type=Path);p.add_argument('--matched-individual',type=Path);OP=p.parse_args();sys.path[:0]=[str(OP.tables_dir.resolve()),str(OP.atlas_dir.resolve())];import tables as T
    out={'ordinary':ordinary(OP)}
    if not OP.ordinary_only and OP.pedigree_observations:out['boundedPedigree']=pedigree(OP)
    if not OP.ordinary_only and OP.matched_individual:out['singleConstructedFamily']=constructed(OP)
    OP.output.write_text(json.dumps(out,allow_nan=False,sort_keys=True,indent=1)+'\n')
