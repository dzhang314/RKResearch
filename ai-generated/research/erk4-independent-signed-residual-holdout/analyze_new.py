#!/usr/bin/env python3
"""Frozen signed coordinates, outer-domain holdout, and q-bit paired arithmetic.
No fits on the new-formulation data, no inference pretending method variants are independent.
"""
from common import *
import argparse,gzip,statistics as st
from collections import defaultdict
import analyze as old
def balanced(rows,key,mode='domain'):
    a=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
    for r in rows:
        if r.get(key) is not None:
            a[r['domain']][r['subtype']][r['id']].append(r[key])
    if mode=='model':return np.mean([np.mean(v,axis=0)for d in a.values()for s in d.values()for v in s.values()],axis=0)
    return np.mean([np.mean([np.mean([np.mean(v,axis=0)for v in s.values()],axis=0)for s in d.values()],axis=0)for d in a.values()],axis=0)
def orth(x):
    a=np.array(x,float);a-=a.mean(axis=0);u,s,_=np.linalg.svd(a,full_matrices=False);k=int(sum(s>1e-10*s[0]));return u[:,:k],s
def sm(x):
    x=np.asarray(x);tol=1e-10*max(1e-300,max(abs(x)))
    d=x[:,None]-x[None,:];return np.where(abs(d)<=tol,0,np.sign(d))
def rank(x,y):
    ii=np.triu_indices(len(y),1);z=sm(y)[ii];p=sm(x)[ii];k=z!=0
    return float(np.mean((1+p[k]*z[k])/2))if np.any(k)else None
def direction(x):
    z=x/x.mean()-1;norm=np.linalg.norm(z)
    return z/norm if norm>1e-10 else None
def scalar_scores(names):
    d={}
    for n in ('relative','conventional'):
        for k in ('L1','L2','Linf','thirdAbsolute'):
            d[n+'-'+k]=np.array([META[m]['norms'][n][k]for m in names])
    return d
def training_prior(names):
    # Freeze the old atlas as training ONLY; held-out new source data not used.
    # Its method panel has only the first 8, hence no fitting to rational near-optima.
    p=OPTIMA.parent/'local-results.json.gz';z=json.load(gzip.open(p,'rt'));c={s['id']:s for s in json.loads((ATLAS/'catalog.json').read_text())}
    tr=[]
    for k,v in z.items():
        for state in (0,1):
            loss=np.array([next(a['principal']**2 for a in v['rows']if a['state']==state and a['div']==1 and a['method']==m)for m in names])
            u=direction(loss)
            if u is not None:tr.append(dict(domain=c[k].get('broad_domain',c[k]['domain']),subtype=c[k]['subtype'],id=k,unit=u,outer=np.outer(u,u),normalized=loss/loss.mean()))
    M=balanced(tr,'outer');mu=balanced(tr,'normalized');_,V=np.linalg.eigh(M)
    return V[:,::-1],mu,len(tr),len(z)
def aggregate(rs):
    keys=set().union(*(r.keys()for r in rs))-{'id','domain','subtype','regime'}
    out={}
    for k in sorted(keys):
        z=[r for r in rs if r.get(k)is not None]
        if z:
            out[k]={'domain':float(balanced(z,k)),'uniformModel':float(balanced(z,k,'model')),
                'minState':min(r[k]for r in z),'maxState':max(r[k]for r in z),
                'domainMeans':{d:float(balanced([r for r in z if r['domain']==d],k))for d in sorted({r['domain']for r in z})},
                'leaveDomainRange':[min(float(balanced([r for r in z if r['domain']!=d],k))for d in {r['domain']for r in z}),max(float(balanced([r for r in z if r['domain']!=d],k))for d in {r['domain']for r in z})]if len({r['domain']for r in z})>1 else None}
    return out
def exact_analysis(da):
    reports={}
    md={s['id']:s for s in da['models']}
    for n in (8,14):
        names=NAMES[:n];cp,cs=orth(C[:n]);xp,xs=orth(X[:n]);quad=np.einsum('ij,ik->ijk',X[:n],X[:n]).reshape(n,-1);qp,qs=orth(np.c_[X[:n],quad])
        scores=scalar_scores(names)
        basis={'clock':cp,'signed':xp,'signedPlusProducts':qp,'fullPrincipal':np.eye(n)}
        train=None
        if n==8:
            V,mu,nt,mt=training_prior(names);train=(nt,mt)
            scores['old-atlas-normalized-loss']=np.sqrt(mu)
            for k in (1,2,3,4):basis['old-atlas-PCA-'+str(k)]=V[:,:k]
        rows=[];zero=0;maxj=0.;minCancel=1.
        byDomain=defaultdict(list)
        for mid,z in da['data'].items():
            s=md[mid];meta={k:s[k]for k in ('id','domain','subtype')}
            for reg in (0,1):
                rec=[r for r in z['comparisons']if r['regime']==reg]
                assert len(rec)==3 and not any(v for r in rec for v in r['refFloors'][:n])
                fine=next(r for r in rec if r['divisor']==4);coarse=next(r for r in rec if r['divisor']==1)
                p=np.array(fine['principalCoefficient'][:n]);maxj=max(maxj,fine['derivativeTaylorCheck']);minCancel=min(minCancel,*fine['cancellationRatio'][:n])
                assert min(fine['cancellationRatio'][:n])>1e-12
                y=np.array(fine['truncation'][:n]);v=direction(p*p);actual=direction(y*y)
                if v is None or actual is None:zero+=1;continue
                r=dict(meta,regime=reg)
                d=p*p-np.mean(p*p);a=np.array(fine['principalLinearized'][str(n)])
                # This analytic linear term is independent of the observed squared-loss
                # projection (uses vectors, not regression on actual method errors).
                assert np.linalg.norm(a-xp@(xp.T@a))<1e-9*max(np.linalg.norm(a),np.linalg.norm(d))
                r['polarizationLinearizedR2']=float(1-np.linalg.norm(d-a)**2/np.linalg.norm(d)**2)
                r['polarizationLinearizedFineRank']=rank(a,y*y)
                for k,Q in basis.items():
                    g=Q@(Q.T@v)
                    r[k+'Energy']=float(min(1,max(0,g@g)))
                    r[k+'ActualEnergy']=float(min(1,max(0,np.sum((actual@Q)**2))))
                    r[k+'FineRank']=rank(g,y*y)
                for k,x in scores.items():
                    r[k+'FineRank']=rank(x,y)
                    r[k+'CoarseRank']=rank(x,np.array(coarse['truncation'][:n]))
                    jj=np.flatnonzero(abs(x-x.min())<=1e-10*max(1e-300,max(abs(x))))
                    r[k+'Regret']=float((y[jj]**2).mean()/(y*y).mean()-(y*y).min()/(y*y).mean())
                    ii,jj=np.triu_indices(n,1);a=np.log(y[ii]/y[jj]);b=np.log(x[ii]/x[jj]);r[k+'LogR2Numerator']=float(np.sum((a-b)**2));r['Denominator']=float(np.sum(a*a))
                # Actual versus full signed principal ratio prediction at finite h.
                ii,jj=np.triu_indices(n,1);a=np.log(y[ii]/y[jj]);b=np.log(p[ii]/p[jj]);r['fullPrincipalLogR2Numerator']=float(np.sum((a-b)**2))
                r['fullPrincipalMagnitudeFineRelativeError']=float(np.max(abs(y/(p*fine['h']**5)-1)))
                # Projection uses held-out task direction; it is NOT an intrinsic method predictor.
                r['three-eighthsSelectedLoss']=float(y[names.index('three-eighths')]**2/np.mean(y*y))
                r['classicalSelectedLoss']=float(y[0]**2/np.mean(y*y))
                rows.append(r)
        agg=aggregate(rows)
        for k in scores:
            a=agg[k+'LogR2Numerator']['domain'];b=agg['Denominator']['domain'];agg[k+'NoFitPairLogR2']=float(1-a/b)
        agg['fullPrincipalNoFitPairLogR2']=float(1-agg['fullPrincipalLogR2Numerator']['domain']/agg['Denominator']['domain'])
        if n==14:
            rational={}
            for m in names:
                if not m.startswith('rational-'):continue
                i=names.index(m);j=names.index(m[len('rational-'):]);v=[]
                for mid,z in da['data'].items():
                    a=md[mid]
                    for r0 in z['comparisons']:
                        ratio=r0['truncation'][i]/r0['truncation'][j]
                        v.append(dict(id=mid,domain=a['domain'],subtype=a['subtype'],
                                      logRatio=math.log(ratio),ratio=ratio))
                rational[m]={'ratioDomainGeo':float(np.exp(balanced(v,'logRatio'))),
                             'minRatio':min(x['ratio']for x in v),'maxRatio':max(x['ratio']for x in v),
                             'targetNormRatio':META[m]['targetRatio']}
            agg['rationalVsOwnOptimum']=rational
        reports[str(n)]={'models':len(da['data']),'informativeStates':len(rows),'noninformative':zero,'rankDimensions':{'clocks':cp.shape[1],'signed':xp.shape[1],'signedPlusProducts':qp.shape[1]},'minCancellationRatio':minCancel,'maxDerivativeTaylorMismatch':maxj,'priorTraining':train,'results':agg,'states':rows}
        print('Panel',n,'dimension',reports[str(n)]['rankDimensions'],'states',len(rows),flush=True)
        for k in ('clock','signed','signedPlusProducts','fullPrincipal','old-atlas-PCA-1','old-atlas-PCA-2','old-atlas-PCA-3','old-atlas-PCA-4'):
            if k+'Energy'in agg:print(k,[round(agg[k+z]['domain'],6)for z in ('Energy','ActualEnergy','FineRank')], 'worst',agg[k+'Energy']['minState'],flush=True)
        for k in scores:print(k,'rank',agg[k+'FineRank']['domain'],'R2',agg[k+'NoFitPairLogR2'],'regret',agg[k+'Regret']['domain'],flush=True)
        print('full principal no-fit pair log-R2:',agg['fullPrincipalNoFitPairLogR2'],flush=True)
    return reports
def arithmetic_analysis(a):
    # Direct use of the previous fixed score definitions, with exactly the
    # independent state distribution and the same three q formats.
    for s in a['models']:s['study']='independent-new-sources'
    old.BITS=(11,24,53)
    p=old.Panel([a],NAMES);leak=json.load(gzip.open(ROUNDOFF/'leakage.json.gz','rt'))['leakage'];scores=json.loads((ROUNDOFF/'analysis.json').read_text())['scores'];scores={m:{int(q):s for q,s in z.items()}for m,z in scores.items()}
    out={'models':len(p.c),'rows':len(p.rows),'states':sum(z['draws']for z in p.refs),'maxReference':max(z['referenceCheck']for z in p.refs),'failures':sum(len(z['failures'])for z in p.refs),
         'ranks':{},'reliability':{},'bias':{},'rankings':{},'summaries':{},'priorRankAgreement':{}}
    prev=json.loads((ROUNDOFF/'analysis.json').read_text())['panels']['all']
    from itertools import combinations
    for k in p.channels:
        out['reliability'][k]=p.rel(k);out['rankings'][k]=p.ranking(k,'rms');out['bias'][k]=p.bias(k);out['summaries'][k]=p.summary(k,'rms')
        if k in ('coefficient','arithmetic','oracleArithmetic','finite','storedFinite'):out['ranks'][k]=p.rank(k,scores,leak)
        qq=[]
        for q in p.q:
            u=dict(prev['rankings'][k][f'q{q}']);v=dict(out['rankings'][k][f'q{q}'])
            qq.append(float(np.mean([(1+np.sign(u[i]-u[j])*np.sign(v[i]-v[j]))/2 for i,j in combinations(NAMES,2)])))
        out['priorRankAgreement'][k]=qq
        print(k,'reliability',out['reliability'][k]['all'],'agreement with previous',qq,'ranking',[(q,out['rankings'][k]['q'+str(q)][:3])for q in p.q],flush=True)
    out['stepScaling']=p.scaling(leak);out['correlation']=p.cov()
    print('Arithmetic rank scores',out['ranks'],flush=True)
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--exact',type=Path,default=B/'exact.json.gz');p.add_argument('--arithmetic',type=Path,default=B/'arithmetic.json.gz');p.add_argument('--output',type=Path,default=B/'summary.json');op=p.parse_args()
    e=json.load(gzip.open(op.exact,'rt'));a=json.load(gzip.open(op.arithmetic,'rt'))
    assert len(e['data'])==len(a['reference'])==12 and not sum(len(z['failures'])for z in a['reference'])
    out={'exact':exact_analysis(e),'arithmetic':arithmetic_analysis(a)}
    op.output.write_text(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
