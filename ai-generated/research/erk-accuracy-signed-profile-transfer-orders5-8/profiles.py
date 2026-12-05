"""Exact signed principal residual geometry on the existing p=5..8 panel."""
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import math,json,gzip
import numpy as np
import gmpy2 as G
from collect import INV,METHODS,TR,RR,ORDERS,fac,sym,BR
def exactrank(X):
    B={}
    for row in X:
        a=list(map(G.mpq,row))
        for i,b in sorted(B.items()):
            if a[i]:
                c=a[i];a=[x-c*y for x,y in zip(a,b)]
        k=next((j for j,v in enumerate(a)if v),None)
        if k is not None:
            t=a[k];B[k]=[v/t for v in a]
    return len(B),sorted(B)
@lru_cache(None)
def arities(t):
    # Positive or zero out-degree counts. For scalar autonomous f every t
    # gives exactly the monomial prod_j f^(j)^count_j; no tree labels.
    a=[0]*len(t)
    a.append(1)
    for u in t:
        b=arities(u)
        a +=[0]*max(0,len(b)-len(a))
        for j,x in enumerate(b):a[j]+=x
    return tuple(a)
def arity_groups(p):
    d=defaultdict(list)
    for j,t in enumerate(TR[p]):d[arities(t)].append(j)
    return list(d.values())
def familyweights(methods):
    k=Counter(INV[m]['family']for m in methods)
    return np.array([1/(len(k)*k[INV[m]['family']])for m in methods])
def spectrum(A,methods,normalize=True,center=False):
    x=np.asarray(A,float)
    if normalize:
        norms=np.linalg.norm(x,axis=1);x=x/np.maximum(norms[:,None],1e-300)
    w=familyweights(methods)
    if center:x=x-w@x
    a=x*np.sqrt(w[:,None]);_,s,V=np.linalg.svd(a,full_matrices=False)
    act=s>1e-11*max(s[0],1e-300)
    q=s*s;f=q/q.sum()if q.sum() else np.zeros_like(q)
    return V[act],{'numericalRank':int(act.sum()),'energyFractions':f.tolist(),'cumulativeEnergy':np.cumsum(f).tolist(),'participationRatio':float(1/(f@f))if f@f else None}
def scalar_exact(E,groups):return [[sum(row[i]for i in g)for g in groups]for row in E]
def principal_arrays(p):
    rr=RR[p];co=[fac(t)*sym(t)for t in TR[p]];r=np.array([[float(v)for v in z]for z in rr])
    e0=[[v/c for v,c in zip(z,co)]for z in rr];e=np.array([[float(v)for v in z]for z in e0]);g=arity_groups(p)
    S0=scalar_exact(e0,g);S=np.array([[float(v)for v in z]for z in S0]);P=np.zeros_like(e)
    for j,ix in enumerate(g):P[:,ix]=S[:,j,None]/len(ix)
    K=e-P
    # Orthogonal splitting preserves scalar profile exactly; no empirical fit.
    assert np.max(np.abs(np.sum(e*e,axis=1)-np.sum(P*P+K*K,axis=1)))<1e-12*max(np.sum(e*e,axis=1))
    for j,ix in enumerate(g):assert np.allclose(P[:,ix].sum(axis=1),S[:,j],rtol=1e-12,atol=1e-300)
    return r,e,np.array(co,float),g,S,P,K,e0,S0
def rank_summary(p):
    names=METHODS[p];r,e,co,g,S,P,K,e0,S0=principal_arrays(p);R0=RR[p]
    def block(ii):
        N=[names[i]for i in ii];R=[R0[i]for i in ii];A=[S0[i]for i in ii]
        rc=[[x-y for x,y in zip(z,R[0])]for z in R[1:]];ac=[[x-y for x,y in zip(z,A[0])]for z in A[1:]]
        re,piv=exactrank(R);ce,cpiv=exactrank(rc)
        out={'methods':N,'methodCount':len(N),'families':len({INV[m]['family']for m in N}),'exactResidualRank':re,'exactCenteredRank':ce,
             'scalarQuotientRank':exactrank(A)[0],'scalarQuotientCenteredRank':exactrank(ac)[0],
             'pivotTrees':[repr(TR[p][j])for j in piv],'centeredPivotTrees':[repr(TR[p][j])for j in cpiv],
             'spectra':{},'scalarProjectionEnergyPerMethod':dict(zip(N,(np.sum(P[ii]*P[ii],axis=1)/np.sum(e[ii]*e[ii],axis=1)).tolist()))}
        for label,X in [('relative',r),('conventional',e),('scalarSignature',S)]:
            for norm in (True,False):
                _,d=spectrum(X[ii],N,normalize=norm);out['spectra'][label+('/shape'if norm else '/raw')]=d
        return out
    all0=block(list(range(len(names))));published=block([i for i,m in enumerate(names)if INV[m]['group']=='published']);stages={}
    for n in sorted({len(INV[m]['tab'][1])for m in names}):
        ii=[i for i,m in enumerate(names)if len(INV[m]['tab'][1])==n]
        if len(ii)>=2:stages[str(n)]=block(ii)
    # Exact stability polynomial grouping (all coefficients, not merely chain defect).
    d=defaultdict(list)
    prof=json.loads((BR/'scores.json').read_text())
    for i,m in enumerate(names):
        A,b=INV[m]['tab'];v=[G.mpq(1)]*len(b);s=[G.mpq(1)]
        for k in range(len(b)):s.append(sum(a*x for a,x in zip(b,v)));v=[sum(a*x for a,x in zip(row,v))for row in A]
        while len(s)>1 and s[-1]==0:s.pop()
        d[tuple(s)].append(i)
    fixed=[block(ii)for ii in d.values()if len(ii)>1]
    return {'treeCount':len(TR[p]),'scalarSignatureDimension':len(g),'all':all0,'published':published,'fixedStages':stages,'fixedStabilityPolynomials':fixed}
if __name__=='__main__':
    ans={str(p):rank_summary(p)for p in ORDERS}
    for p,z in ans.items():
        print(p,z['treeCount'],z['scalarSignatureDimension'])
        for k,v in [('all',z['all']),('published',z['published']),*[(f"stages:{s}",b)for s,b in z['fixedStages'].items()]]:
            print(k,v['methodCount'],v['families'],'exact',v['exactResidualRank'],v['exactCenteredRank'],'scalar',v['scalarQuotientRank'],v['scalarQuotientCenteredRank'])
            print(' shape energy first 1/2/3',v['spectra']['conventional/shape']['cumulativeEnergy'][:3],'relative',v['spectra']['relative/shape']['cumulativeEnergy'][:3])
    Path('profile-ranks.json').write_text(json.dumps(ans,separators=(',',':'),sort_keys=True)+'\n')
