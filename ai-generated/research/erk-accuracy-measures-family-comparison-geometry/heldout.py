#!/usr/bin/env python3
"""No new ODE solves: coordinate-invariant principal-score transfer
on the existing ERK4 panel and the two matched ERK5 fixed-polynomial panels."""
from pathlib import Path
import json,gzip,ast,math,statistics as st,itertools,sys,os
from collections import defaultdict,Counter
from fractions import Fraction as F
import numpy as np
import sympy as S
from family_space import leverage
B=Path(__file__).resolve().parent;BASE=Path(os.environ.get('RK_ATLAS',str(B.parents[1]/'rk-accuracy-benchmark-lane'/'structure_atlas'))).resolve()
COV=Path(os.environ.get('RK_COVERAGE',str(B.parent/'coverage'))).resolve()
R4=Path(os.environ.get('RK4_EMPIRICAL',str(B.parent/'rk4-optima-empirical'))).resolve()
sys.path.insert(0,os.environ.get('RK_FINITE_STEP',str(B.parent/'finite-step')));sys.path.insert(0,str(BASE));sys.path.insert(0,os.environ.get('RK_TABLES',str(BASE.parent)))
import gmpy2 as G
from hierarchy import trees,fac,sym,weights
from matched import tableau
from tables import Q
META={s['id']:s for s in json.loads((BASE/'catalog.json').read_text())}
EXCLUDE={'ramanless-lossy-dimer','goodwin-wage-employment'}
DOMAIN=os.environ.get('RK_DOMAIN_STRATUM','broad_domain')
def domain(meta):return meta.get(DOMAIN,meta['domain'])
def load4():
    D=json.loads((R4/'tables.json').read_text())['methods'];names=list(D);rr=[list(map(F,D[n]['residuals']))for n in names]
    assert [repr(t)for t in trees(5)]==json.loads((R4/'tables.json').read_text())['tree_order']
    scale=np.array([fac(t)*sym(t)for t in trees(5)],float)
    data=json.load(gzip.open(R4/'local-results.json.gz','rt'));out=[]
    for label,v in data.items():
        meta=META[label];dim=len(meta['variables']);h=float(F(meta['h']))
        for state in (0,1):
            r=next(a for a in v['refs']if a[0]==state and a[1]==1);sd=np.array(r[6]);tr=float(sd@sd);tc=float((sd*scale)@(sd*scale))
            cells={d:{x['method']:x for x in v['rows']if x['div']==d and x['state']==state}for d in (1,2)}
            p=np.array([cells[1][n]['principal'] for n in names]);loss=(p/h**5)**2*dim
            actual={d:np.array([cells[d][n]['trunc']**2 for n in names])for d in cells}
            assert not any(cells[d][n]['ref_floor']for d in cells for n in names)
            out.append(dict(model=label,domain=domain(meta),state=state,loss=loss,traceR=tr,traceE=tc,actual=actual))
    return names,rr,out,5
def load5(alpha):
    D=json.load(gzip.open(BASE/'matched-individual-errors.json.gz','rt'));names=D['u'];rn=[]
    for u in names:
        w=weights(tableau(Q(u),Q(alpha)));rn.append([F(str(fac(t)*w(t)-1))for t in trees(6)])
    R=np.array(rn,float);scale=np.array([fac(t)*sym(t)for t in trees(6)],float);Gm=np.load(COV/'atlas-grams.npz')
    out=[];ia=D['alphas'].index(alpha)
    for lab,z in D['observations'].items():
        if lab in EXCLUDE:continue
        meta=META[lab]
        for state in (0,1):
            a=Gm['p5/'+lab+('/1'if state else '')];tr=float(np.trace(a));tc=float(np.dot(np.diag(a),scale*scale))
            loss=np.einsum('ij,jk,ik->i',R,a,R);assert min(loss)>-1e-11*max(1,np.max(abs(loss)))
            loss=np.maximum(loss,0)
            actual={d:np.array(next(v[2][ia]for v in z if v[0]==state and v[1]==d))**2 for d in (1,2)}
            out.append(dict(model=lab,domain=domain(meta),state=state,loss=loss,traceR=tr,traceE=tc,actual=actual))
    return names,rn,out,6
def mean_nested(rows,key):
    # Equal domains, equal prior model within a domain, equal states.
    by=defaultdict(lambda:defaultdict(list))
    for r in rows:
        v=r.get(key)
        if v is not None:by[r['domain']][r['model']].append(v)
    return np.mean([np.mean([np.mean(z,axis=0)for z in d.values()],axis=0)for d in by.values()],axis=0)
def rank_pct(x):
    d=x[:,None]-x[None,:]
    tol=1e-11*max(1e-300,np.max(np.abs(x)))
    return np.mean((d>tol)+.5*(abs(d)<=tol),axis=1)
def prepare(rows,R):
    out=[];zero=0;ties=0
    for r in rows:
        x=r['loss'];m=float(x.mean())
        # Numerical cancellation floor. Only use to avoid normalizing
        # completely invisible principal errors, not fitted to outcomes.
        ceiling=r['traceR']*max(np.sum(np.array(R,float)**2,axis=1))
        if m<=1e-24*max(ceiling,1e-300):
            zero+=1;continue
        panela=x/m;d=panela-1;s=float(np.linalg.norm(d));w=float(np.ptp(panela))
        if w<=1e-10:
            ties+=1;contrast=np.zeros(len(x));regret=np.zeros(len(x));unit=None
        else:contrast=d/s;regret=(panela-min(panela))/w;unit=contrast
        r.update(relative_trace=x/r['traceR'],conventional_trace=x/r['traceE'],
                 panel=panela,contrast=contrast,regret=regret,rank=rank_pct(x),unit=unit)
        out.append(r)
    return out,zero,ties
def sign_matrix(v):
    q=v[:,None]-v[None,:];tol=1e-10*max(1e-300,np.max(abs(v)))
    return ((q>tol).astype(int)-(q<-tol).astype(int))
def evaluate_scores(scores,rows,div):
    # Test only previously measured finite-step errors. Complete pairs;
    # actual ties omitted, predictor ties half correct.
    result={};ns=len(next(iter(scores.values())))
    for key,score in scores.items():
        m=defaultdict(list);errs=defaultdict(list);regrets=defaultdict(list);viol=defaultdict(list);nPairs=0
        P=sign_matrix(np.asarray(score,float));ii=np.triu_indices(ns,1)
        best=np.flatnonzero(abs(score-min(score))<=1e-10*max(1e-300,np.max(abs(score))))
        for r in rows:
            y=r['actual'][div];T=sign_matrix(y)[ii];keep=T!=0
            if not np.any(keep):continue
            per=(1+T[keep]*P[ii][keep])/2;nPairs+=sum(keep);m[r['model']].append(float(per.mean()))
            z=y/y.mean();errs[r['model']].append(float(z[best].mean()));regrets[r['model']].append(float(z[best].mean()-min(z)))
            if key=='panel_worst':viol[r['model']].append(float(max(z-score)))
        result[key]=dict(pairRank=float(st.mean(st.mean(v)for v in m.values()))if m else None,models=len(m),pairs=int(nPairs),
                         selectedNormalizedLoss=float(st.mean(st.mean(v)for v in errs.values()))if errs else None,
                         selectedNormalizedRegret=float(st.mean(st.mean(v)for v in regrets.values()))if regrets else None,
                         maxActualEnvelopeExcess=max((max(v)for v in viol.values()),default=None),selected=list(map(int,best)))
    return result
def static(R,n,rank):
    scale=np.array([fac(t)*sym(t)for t in trees(n)],float);m=np.array(R,float);e=m/scale;prob=n/scale
    return {'relative_max':np.max(abs(m),axis=1),'relative_L1':np.sum(abs(m),axis=1),'relative_L2':np.sum(m*m,axis=1),
            'conventional_L1':np.sum(abs(e),axis=1),'conventional_L2':np.sum(e*e,axis=1),
            'recursive_RMS':np.sum(m*m*prob,axis=1),'family_leverage':leverage(m,rank),
            'centered_leverage':leverage(m,rank-1,True)}
def trainscores(rs,static0):
    s=dict(static0)
    for k in ('relative_trace','conventional_trace','panel','contrast','regret','rank'):s[k+'_mean']=mean_nested(rs,k)
    s['panel_worst']=np.max([r['panel']for r in rs],axis=0)
    s['regret_worst']=np.max([r['regret']for r in rs],axis=0)
    return s
def dimension(rows):
    # Uniform per prior domain, model, state on nonconstant comparison shapes.
    by=defaultdict(lambda:defaultdict(list))
    for r in rows:
        if r['unit'] is not None:by[r['domain']][r['model']].append(r['unit'])
    z=[]
    for d in by.values():
        for v in d.values():
            w=1/(len(by)*len(d)*len(v));z.extend((w,x)for x in v)
    mom=sum(w*np.outer(x,x)for w,x in z);mu=sum(w*x for w,x in z);cov=mom-np.outer(mu,mu)
    def res(a):
        v=np.maximum(np.linalg.eigvalsh(a)[::-1],0);norm=v.sum();v=v/norm if norm else v
        return {'eigenFractions':list(map(float,v)), 'participationRatio':float(1/sum(v*v)), 'cum3':float(sum(v[:3]))}
    return {'secondMoment':res(mom),'centeredCovariance':res(cov),'numInformative':len(z)}
def summary(label,names,R,raw,n,rank):
    rows,zero,ties=prepare(raw,R);S=static(R,n,rank);domains=sorted({r['domain']for r in rows});agg={}
    print(label,'models',len({r['model']for r in raw}),'states',len(raw),'zero principal frames',zero,'noninformative ties',ties,'domains',len(domains),flush=True)
    print('family leverage',dict(zip(names,np.round(S['family_leverage'],6))),'centered',dict(zip(names,np.round(S['centered_leverage'],6))),flush=True)
    print('comparison PCA',dimension(rows),flush=True)
    # Train/test entire domain holdout. No fitted coefficients. Include
    # all finite actual target records for held-out domain, even if local
    # principal image was zero (when actual still informative).
    for div in (1,2):
        z={}
        for dom in domains:
            tr=[r for r in rows if r['domain']!=dom];te=[r for r in raw if r['domain']==dom]
            if not tr or not te:continue
            sc=trainscores(tr,S);z[dom]=evaluate_scores(sc,te,div)
        report={}
        for k in next(iter(z.values())):
            qq=[v[k]for v in z.values()if v[k]['pairRank']is not None]
            report[k]={'rankDomain':st.mean(v['pairRank']for v in qq),'selectedLossDomain':st.mean(v['selectedNormalizedLoss']for v in qq),
                       'selectedRegretDomain':st.mean(v['selectedNormalizedRegret']for v in qq),'domainCount':len(qq)}
            if k=='panel_worst':report[k]['worstActualExcess']=max(v['maxActualEnvelopeExcess']for v in qq)
        agg[str(div)]={'scores':report,'byDomain':z}
        print('  div',div,'LODO score rank / selection loss / regret')
        for k,v in report.items():print('  ',k,round(v['rankDomain'],5),round(v['selectedLossDomain'],5),round(v['selectedRegretDomain'],5),flush=True)
    # Full-panel score ordering, mathematical descriptions of average/worst
    # tasks, not heldout accuracy claims.
    allsc=trainscores(rows,S);opt={k:names[int(np.argmin(v))]for k,v in allsc.items()}
    print('Full prior panel objective choices',opt,flush=True)
    return {'names':names,'zeroPrincipal':zero,'ties':ties,'dimension':dimension(rows),'LODO':agg,'allScores':{k:list(map(float,v))for k,v in allsc.items()},'best':opt}
def main():
    data={}
    z=load4();data['ERK4']=summary('ERK4',*z,5)
    for a in ('1/720','1/1000'):
        z=load5(a);data['ERK5-'+a]=summary('ERK5 '+a,*z,3)
    (B/f'heldout-results-{DOMAIN}.json').write_text(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
