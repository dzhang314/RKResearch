#!/usr/bin/env python3
"""Exact intrinsic norms vs principal local/global and existing finite-step errors.
No ODE solves. The control family and pedigree labels preserve dependence."""
from pathlib import Path
import sys,itertools,math,json,gzip,statistics
from collections import defaultdict
import numpy as np
from fractions import Fraction as F
import sympy as sp
H=Path(__file__).resolve().parent
PREV=next(d for d in (H.parent/'finite-step',H.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file())
sys.path.insert(0,str(PREV))
from hierarchy import Q,trees,fac,sym,branch,weights,exact_chain
COV=next(d for d in (H.parent/'coverage',H.parent/'erk-accuracy-measures-geometry-coverage')if (d/'coverage.py').is_file())
GLOB=next(d for d in (H.parent/'global-geometry',H.parent/'erk-accuracy-measures-global-principal-error')if (d/'global_jet.py').is_file())
sys.path.insert(0,str(COV))
from coverage import capacity
# Use exact rational squared norm comparisons; squares give same ordering.
def metrics(T,p):
    n=p+1;ts=trees(n);w=weights(T);r=[fac(t)*w(t)-1 for t in ts]
    a=[Q(fac(t)*sym(t))for t in ts];pi=[Q(n)/z for z in a]
    assert sum(pi)==1
    e=[v/z for v,z in zip(r,a)]
    m=dict(relativeMax=max(map(abs,r)),symL2=sum(z*z for z in e),
           gaussianG2=sum(v*v/Q(fac(t)**2*sym(t))for t,v in zip(ts,r)),
           recursiveRMS=sum(w*z*z for w,z in zip(pi,r)),
           recursiveMean=sum(w*abs(z)for w,z in zip(pi,r)),
           relativeL2=sum(z*z for z in r),signedExp=abs(sum(w*z for w,z in zip(pi,r))),
           chain=abs(next(z for z,t in zip(r,ts)if not branch(t))),
           maxBranch=max(abs(z)for z,t in zip(r,ts)if branch(t)))
    return r,m
def nested(V):
    if not V:return None
    if len(V[0][0])==0:return statistics.mean(v for _,v in V)
    d=defaultdict(list)
    for k,v in V:d[k[0]].append((k[1:],v))
    return statistics.mean(nested(x) for x in d.values())
def sign(x):return int(x>0)-int(x<0)
def rounded(v):return float(f'{v:.10g}')
def pairset(methods,disjoint):
    out=[]
    for (n,a),(m,b) in itertools.combinations(methods.items(),2):
        if disjoint and set(a['parents'])&set(b['parents']):continue
        key=tuple(sorted((tuple(sorted(a['parents'])),tuple(sorted(b['parents']))))) if disjoint else tuple(sorted((n,m)))
        out.append((n,m,key))
    return out
def cases_base(sp,reg):return (sp.get('broad_domain',sp['domain']),sp['subtype'],sp['duplicate_group'],sp['id'],reg)
def make_methods(base,atlas,factor):
    sys.path.insert(0,str(base));sys.path.insert(0,str(atlas));import tables,matched
    inv=tables.load();S={}
    def add(g,n,p,T,parents):
        r,m=metrics(T,p);S.setdefault(g,{})[n]={'r':r,'m':m,'parents':list(parents),'p':p}
    for n,d in inv.items():add('named'+str(d['p']),n,d['p'],d['tab'],[d['family']])
    for alpha in ('1/720','1/1000'):
        for u in matched.U:add('six@'+alpha,u,5,matched.tableau(Q(u),Q(alpha)),['same design'])
    pd=json.loads((factor/'pedigree-results.json').read_text())
    for n,d in pd['mixtures'].items():
        a,k=n.split('@',1);ws={m:Q(v)for m,v in d['fractions'].items()}
        tab=tables.assemble([(inv[m]['tab'],v)for m,v in ws.items()])
        _,rr,l,first,*_=exact_chain(tab,5);assert rr==[Q(a)*720-1] or (a=='1/720' and rr==[0])
        add('mixture@'+a,k,5,tab,{inv[m]['family']for m in ws})
    return S
def geometry_cases(base,atlas,p,which):
    if which=='local':
        meta={s['id']:s for s in json.loads((atlas/'catalog.json').read_text())}
        src=np.load(H/'atlas-mid-grams.npz') if p in (6,7) and (H/'atlas-mid-grams.npz').is_file() else np.load(COV/'atlas-grams.npz')
        for k in src.files:
            if not k.startswith(f'p{p}/'):continue
            n=k.split('/',1)[1];baseid=n.rsplit('/',1)[0] if n.endswith('/1') else n
            s=meta[baseid];reg=int(n.endswith('/1'))
            if baseid in ('goodwin-wage-employment','ramanless-lossy-dimer'):continue
            yield cases_base(s,reg),src[k]
    else:
        meta={s['key']:s for s in json.loads((base/'cases.json').read_text())}
        src=np.load(GLOB/'global-grams.npz')
        for k in src.files:
            if not k.startswith(f'p{p}/'):continue
            n=k.split('/',1)[1];id,hor=n.rsplit('/',1);s=meta[id]
            if s.get('stress')or id=='HIRES early transient'or 'unit-scaled'in id:continue
            yield (s['model'],id,hor),src[k]
def principal_comparison(methods,rec,disjoint):
    pairs=pairset(methods,disjoint);names=list(methods);R=np.array([[float(z)for z in methods[m]['r']]for m in names]);norms=list(methods[names[0]]['m'])
    data=defaultdict(list);cancellations=[];frames=0;tie=0
    for key,Qm in rec:
        truth=np.einsum('ij,jk,ik->i',R,Qm,R);d=np.maximum(np.diag(Qm),0)
        assert np.all(truth>=-1e-10*np.sum(R*R,axis=1)-1e-100)
        truth=np.maximum(truth,0)
        diag2=R**2@d;diag1=(np.abs(R)@np.sqrt(d))**2
        C=np.sqrt(np.divide(truth,diag1,out=np.zeros_like(truth),where=diag1>0))
        for n,c in zip(names,C):
            if diag1[names.index(n)]>0:cancellations.append(float(c))
        per=0
        for n,m,k in pairs:
            i=names.index(n);j=names.index(m);t=sign(rounded(truth[i])-rounded(truth[j]))
            if not t:tie+=1;continue
            per+=1
            p={a:sign(methods[n]['m'][a]-methods[m]['m'][a])for a in norms}
            p.update(diagonalRMS=sign(rounded(diag2[i])-rounded(diag2[j])),
                     diagonalL1=sign(rounded(diag1[i])-rounded(diag1[j])))
            for a,b in p.items():data[a].append((key+(k,), (1+t*b)/2))
        if per:frames+=1
    c=np.quantile(cancellations,[0,.1,.5,.9,1]).tolist() if cancellations else []
    return dict(frames=frames,ties=tie,pairs=len(pairs),metrics={a:nested(v)for a,v in data.items()},cancellationRatioQuantiles=c)
def observed_comparison(methods,frames,disjoint):
    pairs=pairset(methods,disjoint);obs=defaultdict(list);count=0;Np=set();groups=set()
    for label,loss in frames:
        num=0
        for n,m,k in pairs:
            if n not in loss or m not in loss:continue
            s=sign(rounded(loss[n])-rounded(loss[m]))
            if not s:continue
            num+=1;Np.add(k)
            for a,v in methods[n]['m'].items():obs[a].append((label+(k,), (1+s*sign(v-methods[m]['m'][a]))/2))
        if num:count+=1;groups.add(label[:-2]if len(label)>2 else label)
    return dict(frames=count,ancestryPairGroups=len(Np),model_groups=len(groups),metrics={a:nested(v)for a,v in obs.items()})
def actual_pedigree(factor,atlas,mix):
    sys.path.insert(0,str(factor));from earth_atlas import S as EARTH
    other=json.loads((atlas/'catalog.json').read_text())
    meta={s['id']:('earth',s)for s in EARTH};meta.update({s['id']:('other',s)for s in other})
    raw=json.load(gzip.open(factor/'pedigree-observations.json.gz','rt'))
    for key,ws in raw.items():
        src,s=meta[key]
        for row in ws.values():
            if row['target']!=mix or row['identical']:continue
            # Matches pedigree worker's source/domain/subtype/family nesting;
            # cells within case/method pair are equally represented.
            label=(src,s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group'],key,row['reg'],row['div'])
            yield label,row['errors']
def actual_matched(atlas,alpha):
    rawfile=atlas/'matched-individual-errors.json.gz'
    if not rawfile.exists():return
    raw=json.load(gzip.open(rawfile,'rt'));scores=json.load(gzip.open(atlas/'matched-polynomials.json.gz','rt'))
    meta={s['id']:s for s in json.loads((atlas/'catalog.json').read_text())}
    i=raw['alphas'].index(alpha)
    for key,rows in raw['observations'].items():
        if key in ('goodwin-wage-employment','ramanless-lossy-dimer'):continue
        for reg,div,vals in rows:
            # Use original matched family identically-zero-prediction flag.
            sp=scores['data'][key]['spread'];flag=next(v[4]for v in sp if v[:3]==[reg,div,alpha])
            if flag:continue
            yield cases_base(meta[key],reg)+(div,),dict(zip(raw['u'],vals[i]))
def actual_named(atlas,p):
    for s in json.loads((atlas/'catalog.json').read_text()):
        if s['id'] in ('goodwin-wage-employment','ramanless-lossy-dimer'):continue
        f=atlas/'cache'/f'{s["id"]}.json.gz'
        if not f.is_file():continue
        rows=json.load(gzip.open(f,'rt'))[0];groups=defaultdict(dict)
        for name,m,reg,div,bits,tr,*_ in rows:
            if bits!=53:continue
            groups[reg,div][m]=tr
        for (r,d),z in groups.items():yield cases_base(s,r)+(d,),z
def actual_global(base,p):
    meta={s['key']:s for s in json.loads((base/'cases.json').read_text())}
    A=json.load(gzip.open(base/'trajectories.json.gz','rt'));groups=defaultdict(dict)
    for row in A['data']:
        r=dict(zip(A['columns'],row));k=r['problem'];s=meta[k]
        if r['q']!=53 or s.get('stress')or k=='HIRES early transient'or 'unit-scaled'in k:continue
        groups[k,r['horizon'],r['grid']][r['method']]=r['trunc_final']
    for (k,T,g),d in groups.items():yield (meta[k]['model'],k,T,g),d
def exact_rank_rows(rows):
    a=sp.Matrix([[sp.Rational(str(v))for v in row]for row in rows])
    piv=a.T.rref()[1]
    return len(piv),list(piv)
def identifiability(methods,rec):
    if not rec:return {}
    names=list(methods);rows=[methods[n]['r']for n in names];n=methods[names[0]]['p']+1
    rank,piv=exact_rank_rows(rows);ar,_=exact_rank_rows([[a-b for a,b in zip(r,rows[0])]for r in rows])
    if rank==0:return {}
    R=np.array([[float(v)for v in row]for row in rows])
    matrices=[q for _,q in rec]
    out={'spanRank':rank,'affineRank':ar}
    for lab,D in [('relative',np.ones(R.shape[1])),('symmetryCoefficient',np.array([1/(fac(t)*sym(t))for t in trees(n)]))]:
        # Coordinate change e=D*r. Q'=D^-1 Q D^-1, normalized after restriction.
        basis=np.linalg.qr((R[piv]*D).T)[0][:,:rank]
        C=[]
        for q in matrices:
            z=basis.T@(q/D[:,None]/D[None,:])@basis;trace=np.trace(z)
            # A truly zero map carries no principal information on this span;
            # compare against numerical near-zero cancellation.
            if trace>1e-25*np.linalg.norm(q/D[:,None]/D[None,:]):C.append(z/trace)
        out[lab]={'visibleForms':len(C),'capacity':capacity(C)[0]if C else None}
    # On fixed tableaux only differences of rr^T matter to rankings.
    rr0=rows[0]
    dot=lambda a,b:sum(v*w for v,w in zip(a,b))
    L0=dot(rr0,rr0)**2
    # Gram of lifted differences; exact rank equals rank of this small matrix.
    gram=[[dot(a,b)**2-dot(a,rr0)**2-dot(b,rr0)**2+L0 for b in rows[1:]]for a in rows[1:]]
    lr,ind=exact_rank_rows(gram);out['liftedPairRank']=lr
    if lr:
        ll=np.array([(np.outer(R[i+1],R[i+1])-np.outer(R[0],R[0])).ravel() for i in ind])
        B=np.linalg.qr(ll.T)[0][:,:lr]
        Z=np.array([q.ravel()@B for q in matrices]);sv=np.linalg.svd(Z,compute_uv=False)
        out['normalizedProjectionSingularValues']=(sv/sv[0]).tolist() if sv[0] else []
    return out
def main(base,atlas,factor):
    M=make_methods(base,atlas,factor);out={}
    for g,ms in M.items():
        p=next(iter(ms.values()))['p'];disjoint=not g.startswith('six@');print(g,'methods',len(ms),'order',p,flush=True)
        row={};out[g]=row
        for kind in ('local','global'):
            rec=list(geometry_cases(base,atlas,p,kind))
            if not rec:continue
            row[kind]=principal_comparison(ms,rec,disjoint);row[kind+'Identifiability']=identifiability(ms,rec)
            print(kind,row[kind],flush=True);print('identifiability',row[kind+'Identifiability'],flush=True)
        if g.startswith('mixture@'):
            row['measuredFiniteStep']=observed_comparison(ms,actual_pedigree(factor,atlas,g.split('@')[1]),True)
        elif g.startswith('six@'):
            row['measuredFiniteStep']=observed_comparison(ms,actual_matched(atlas,g.split('@')[1]),False)
        else:
            row['measuredFiniteStep']=observed_comparison(ms,actual_named(atlas,p),True)
            row['measuredGlobal']=observed_comparison(ms,actual_global(base,p),True)
        print('actual',row.get('measuredFiniteStep'),row.get('measuredGlobal'),flush=True)
    (H/'norm-results.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    (H/'norm-scores.json').write_text(json.dumps({g:{m:{k:str(v)for k,v in d['m'].items()}for m,d in x.items()}for g,x in M.items()},indent=1,sort_keys=True)+'\n')
if __name__=='__main__':main(*(Path(s).resolve()for s in sys.argv[1:4]))
