"""Analyse one declared distribution panel. No winner chosen or tuned on the test results.
All comparisons balance source / broad field / subtype / structure and constructor pairs.
Precision and mesh are repeated within-case conditions. Crossed regression holds out entire
pairs of construction families and a whole scientific source/domain; consensus transfer is
an explicitly easier same-method diagnostic. Method-only predictors require no ODE data.
"""
from pathlib import Path
from collections import Counter,defaultdict
import argparse,gzip,itertools,json,math,statistics as st
import numpy as np
from scipy.stats import rankdata
import gmpy2 as G

def bw(keys):
    keys=list(keys)
    if not keys:return np.empty(0)
    # Give equal weight to children recursively and repeated leaf observations jointly.
    children=[Counter(k[:-1] for k in set(r[:i+1] for r in keys)) for i in range(len(keys[0]))]
    repeats=Counter(keys)
    w=np.array([1/(math.prod(k[t[:i]] for i,k in enumerate(children))*repeats[t]) for t in keys])
    return w/w.sum()

def merge_scores(table_dir,const,theory=None):
    from tables import load
    base=json.loads((table_dir/'scores.json').read_text());s0=json.loads(const.read_text())['scores'];out={}
    for m,info in load().items():
        A,b=info['tab'];z=base[m]
        for q in (11,24,53):
            with G.context(precision=q):
                wb=[G.mpq(G.mpfr(v)) for v in b if v]
            def power_of_two(x):
                x=abs(x);u,v=int(x.numerator),int(x.denominator)
                return u>0 and (u&(u-1))==0 and (v&(v-1))==0
            def sqrtnorm(a):return math.sqrt(float(sum(v*v for v in a)))
            # Independent roundoff surrogates: output product/partial sum and
            # final h multiplication energy; exact zero rows are not formed by this code.
            d=s0[m][str(q)]
            out[m,q]={
                'sumB':z['sumB'],'bL2':d['bL2'],'prefixL2':d['prefixL2'],
                'outputIndependentEnergy':math.sqrt(1+d['dotMajorant']**2),
                'nonPowerOutputProductEnergy':sqrtnorm(x for x in wb if not power_of_two(x)),
                'activeStageL2':sqrtnorm(a for row,a in zip(A,b) if any(row)),
                'pathMajorant':z['absolutePathMajorant'],'constantRMS':d['constantRMS'],
                'constantAbsoluteMean':d['constantAbsoluteMean'],
                'stageCount':len(b),'nonzeroWeights':d['nonzeroWeights']}
    if theory is not None:
        # Generic expected-energy packet format: {method:{score:number,...}}
        # or {method:{'11':{...},'24':{...},'53':{...}}}. Key set fixed on first row.
        th=json.loads(theory.read_text())
        for (m,q),v in out.items():
            z=th[m].get(str(q),th[m]);z=z.get('rms',z);v.update({'theory/'+k:float(x) for k,x in z.items() if isinstance(x,(int,float)) and math.isfinite(x)})
    return out,base

def weighted_quantiles(arr,weight,qs=(.1,.5,.9,.95)):
    w=np.broadcast_to(weight,arr.shape).ravel();a=np.asarray(arr).ravel()
    keep=np.isfinite(a)&(w>0);a,w=a[keep],w[keep]
    if len(a)==0:return [None]*len(qs)
    ix=np.argsort(a);a,w=a[ix],w[ix];cdf=(np.cumsum(w)-w/2)/w.sum()
    return [float(x) for x in np.interp(qs,cdf,a)]

class Panel:
    def __init__(self,data,scores,base,p,group,positive=False):
        self.data=data;self.scores=scores;self.base=base
        self.methods=[m for m,v in data['methods'].items() if v['p']==p and (group=='all' or v['group']==group) and (not positive or scores[m,11]['sumB']==1)]
        self.keys=[(s['study'],s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group'],s['id']) for s in data['models']]
        self.cases=[k[-1] for k in self.keys];self.q=(11,24,53);self.mesh=tuple(a[0] for a in data['steps']);self.modes=tuple(data['channels'])
        self.families={m:base[m]['family'] for m in self.methods}
        self.pairs=[(i,j) for i,j in itertools.combinations(self.methods,2) if self.families[i]!=self.families[j]]
        self.parent=[tuple(sorted([self.families[i],self.families[j]])) for i,j in self.pairs]
        self.famlist=sorted(set(self.families.values()))
        self.fmsets=sorted(set(self.parent));self.cols=list(scores[self.methods[0],11]) if self.methods else []
        self.M=dict((tuple(r[:5]),r[5:]) for r in data['data'])
        self.W=bw(self.keys)[:,None,None,None]*bw([(p,) for p in self.parent])[None,None,None,:]/len(self.q)/len(self.mesh)
        z=np.array([[[rankdata([scores[m,q][col] for m in self.methods])/(len(self.methods)-1) for col in self.cols] for q in self.q]])[0].transpose(0,2,1)
        self.X=np.array([[v[self.methods.index(i)]-v[self.methods.index(j)] for i,j in self.pairs] for v in z]) # Q,pair,metric
    def value(self,mode,metric):
        """case, q, mesh, method, replicate."""
        j=self.data['statistics'].index(metric)
        a=np.array([[[[[vals[j] for vals in self.M[k,m,q,h,mode]] for m in self.methods] for h in self.mesh] for q in self.q] for k in self.cases])
        return a
    def sign(self,V):
        return np.stack([np.sign(V[:,:,:,self.methods.index(i),:]-V[:,:,:,self.methods.index(j),:]) for i,j in self.pairs],axis=3) # C,Q,H,pair,rep
    def metric(self,Y,X,select=None):
        # Include actual ties in tie fractions, not in predictive conditional concordance.
        W=self.W if select is None else self.W*select
        keep=(Y!=0)
        vals=W*keep
        den=np.sum(vals)
        return None if den==0 else float(np.sum(vals*(1+Y*np.sign(X))/2)/den)
    def reliability(self,V):
        S=self.sign(V);Y=S[...,0];a,b=S[...,1],S[...,2];keep=(a!=0)&(b!=0)
        with np.errstate(divide='ignore',invalid='ignore'):
            ratio=np.abs(np.log2(V[...,1]/V[...,2]))
        mw=bw([(self.families[m],) for m in self.methods]);we=bw(self.keys)[:,None,None,None]*mw[None,None,None,:]/len(self.q)/len(self.mesh)
        def agreement(c,d,weight):
            use=weight*((c!=0)&(d!=0));return float(np.sum(use*(1+c*d)/2)/use.sum()) if use.sum() else None
        ans={'betweenIndependentHalves':agreement(a,b,self.W),'nontrivialHalfOrderingFraction':float(np.sum(self.W*keep)),
             'actualTieFraction':float(np.sum(self.W*(Y==0))), 'log2HalfEstimateRatioPercentiles':weighted_quantiles(ratio,we,qs=(.5,.9,.95)),
             'baseVsTenth':agreement(Y[:,:,0,:],Y[:,:,1,:],self.W[:,:,0,:]),
             'q11VsQ24':agreement(Y[:,0],Y[:,1],self.W[:,0]),'q24VsQ53':agreement(Y[:,1],Y[:,2],self.W[:,0])}
        return ans
    def consensus(self,Y,ix):
        """Train empirical majority for each same-method pair on all other groups."""
        pro=np.zeros_like(Y,float);keys=[k[ix] for k in self.keys]
        if len(set(keys))<2:return None
        for g in sorted(set(keys)):
            c=np.array([i for i,k in enumerate(keys) if k!=g]);e=np.array([i for i,k in enumerate(keys) if k==g])
            w=bw([self.keys[i] for i in c]);win=np.tensordot(w,Y[c],axes=(0,0))
            pro[e]=np.where(abs(win)<1e-12,0,win)
        return pro
    def fit(self,Y,ix,features):
        """Cold start: no outcome for either tested family *or* entire target ODE group."""
        cols=[self.cols.index(c) for c in features]
        keys=[k[ix] for k in self.keys];X=self.X[:,:,cols];Z=np.zeros_like(Y,float);rr=[]
        if len(set(keys))<2:return None
        for g in sorted(set(keys)):
            c=np.array([i for i,k in enumerate(keys) if k!=g]);e=np.array([i for i,k in enumerate(keys) if k==g]);cw=bw([self.keys[i] for i in c])
            yy=np.tensordot(cw,Y[c],axes=(0,0));inc=np.tensordot(cw,(Y[c]!=0).astype(float),axes=(0,0))
            for fg in self.fmsets:
                tr=np.array([not(set(p)&set(fg)) for p in self.parent]);te=np.array([p==fg for p in self.parent])
                fam=set(v for p,on in zip(self.parent,tr) if on for v in p)
                if len(fam)<3:return None # not enough independent families to fit
                pw=bw([(p,) for p,on in zip(self.parent,tr) if on])
                # Separate format fits; both meshes within format, source-balanced; no intercept.
                te_inds=np.where(te)[0]
                for q in range(len(self.q)):
                    for mesh in range(len(self.mesh)):
                        xx=X[q][tr];count=inc[q,mesh,tr];target=np.divide(yy[q,mesh,tr],count,out=np.zeros_like(count),where=count>0)
                        w=pw*count;root=np.sqrt(w);coef,res,rank,sv=np.linalg.lstsq(root[:,None]*xx,root*target,rcond=None)
                        rr.append(rank<len(cols));pr=X[q][te]@coef
                        for j in e:Z[j,q,mesh,te_inds]=pr
        return np.where(abs(Z)<1e-12,0,Z)
    def diagnostics(self,Y,pr,detail=False):
        out={'concordance':self.metric(Y,pr)}
        if detail:
            out['bySource']={g:self.metric(Y,pr,np.array([k[0]==g for k in self.keys])[:,None,None,None]) for g in sorted({k[0] for k in self.keys})}
            out['byBits']={q:self.metric(Y,pr,np.array([x==q for x in self.q])[None,:,None,None]) for q in self.q}
            out['byMesh']={s:self.metric(Y,pr,np.array([x==s for x in self.mesh])[None,None,:,None]) for s in self.mesh}
            def delete(ix):
                vals=[]
                for g in set(k[ix] for k in self.keys):
                    ci=np.array([i for i,k in enumerate(self.keys) if k[ix]!=g])
                    if not len(ci):continue
                    w=bw([self.keys[i] for i in ci])[:,None,None,None]*bw([(p,) for p in self.parent])[None,None,None,:]/len(self.q)/len(self.mesh)
                    W=w*(Y[ci]!=0);den=W.sum()
                    if den:vals.append(float(np.sum(W*(1+Y[ci]*np.sign(pr[ci]))/2)/den))
                return [min(vals),max(vals)] if vals else None
            out['leaveDomainSensitivity']=delete(1);out['leaveSubtypeSensitivity']=delete(2);out['leaveSourceSensitivity']=delete(0)
            ff=[]
            for g in self.famlist:
                pi=np.array([g not in p for p in self.parent]);p0=[p for p,on in zip(self.parent,pi) if on]
                if not p0:continue
                w=bw(self.keys)[:,None,None,None]*bw([(p,) for p in p0])[None,None,None,:]*(Y[...,pi]!=0)/len(self.q)/len(self.mesh)
                if w.sum():ff.append(float((w*(1+Y[...,pi]*np.sign(pr[...,pi]))/2).sum()/w.sum()))
            out['leaveFamilySensitivity']=[min(ff),max(ff)] if ff else None
        return out
    def calc(self,mode,metric,dofit=True):
        V=self.value(mode,metric);Y=self.sign(V)[...,0]
        ans={'reliability':self.reliability(V),'scores':{}}
        X=np.broadcast_to(self.X[None,:,None,:,:],Y.shape+(len(self.cols),))
        for j,c in enumerate(self.cols):
            ans['scores'][c]=self.diagnostics(Y,X[...,j],detail=True)
        for k,ix in [('source',0),('domain',1)]:
            pr=self.consensus(Y,ix)
            ans['consensus/'+k]=None if pr is None else self.diagnostics(Y,pr,True)
            if dofit:
                groups={'l2prefix':['bL2','prefixL2'],'energyCancel':['sumB','outputIndependentEnergy','pathMajorant'],'mantissa':['sumB','prefixL2','constantRMS']}
                for c in ('theory/outputEnergy','theory/smallStepWithOracle','theory/negativeIntervalWithOracle'):
                    if c in self.cols:groups[c+'+sumB']=['sumB',c]
                for n,cols in groups.items():
                    pr=self.fit(Y,ix,cols);ans.setdefault('coldFit/'+k,{})[n]=None if pr is None else self.diagnostics(Y,pr,True)
        # Effect sizes, not only ordinal agreement; ratio relative across methods, not universal prediction.
        E=V[...,0];a=np.min(E,axis=-1);b=np.max(E,axis=-1);casew=bw(self.keys)[:,None,None]/len(self.q)/len(self.mesh)
        with np.errstate(divide='ignore',invalid='ignore'):
            ratio=np.log2(b/a);ratios=[]
            for i,j in self.pairs:
                u,v=E[...,self.methods.index(i)],E[...,self.methods.index(j)];ratios.append(abs(np.log2(u/v)))
        ans['log2WithinCaseQMaxOverMin']=weighted_quantiles(ratio,casew)
        ans['log2WithinPairAbsRatio']=weighted_quantiles(np.stack(ratios,axis=-1),self.W)
        # Direct arithmetic RMS relative to ulp magnitude benchmark, as fundamental scale.
        mw=bw([(self.families[m],) for m in self.methods]);ans['valuePercentiles']=weighted_quantiles(E,bw(self.keys)[:,None,None,None]*mw[None,None,None,:]/len(self.q)/len(self.mesh))
        return ans
    def oracle_compare(self,mode,metric):
        a=self.value('full'+mode,metric)[...,0];b=self.value('oracle'+mode,metric)[...,0]
        with np.errstate(divide='ignore',invalid='ignore'):r=np.log2(a/b)
        Y=self.sign(self.value('full'+mode,metric))[...,0];Z=self.sign(self.value('oracle'+mode,metric))[...,0]
        w=bw(self.keys)[:,None,None,None]*bw([(self.families[m],) for m in self.methods])[None,None,None,:]/len(self.q)/len(self.mesh)
        return {'log2FullOverOraclePercentiles':weighted_quantiles(r,w),'fullOracleRankConcordance':self.metric(Y,Z), 'oracleActualTieFraction':float(np.sum(self.W*(Z==0)))}
    def bias(self,mode):
        V=self.value(mode,'rms')[...,0];B=self.value(mode,'biasNorm')[...,0]
        with np.errstate(divide='ignore',invalid='ignore'):r=B/V
        w=bw(self.keys)[:,None,None,None]*bw([(self.families[m],) for m in self.methods])[None,None,None,:]/len(self.q)/len(self.mesh)
        return {'biasToRMSPercentiles':weighted_quantiles(r,w)}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--input',type=Path,required=True);p.add_argument('--constant',type=Path,required=True);p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--theory',type=Path);p.add_argument('--output',type=Path,required=True);p.add_argument('--no-fit',action='store_true');op=p.parse_args()
    import sys;sys.path.insert(0,str(op.tables_dir.resolve()));raw=json.load(gzip.open(op.input,'rt'));scores,base=merge_scores(op.tables_dir,op.constant,op.theory)
    ans=dict(models=len(raw['models']),draws=raw['draws'],q=[11,24,53],methods=len(raw['methods']),results={})
    for order,cohort,pos in [(5,'published',False),(5,'published',True),(5,'all',False),(6,'published',False),(6,'all',False),(7,'all',False),(8,'all',False)]:
        P=Panel(raw,scores,base,order,cohort,pos)
        if len(P.pairs)<1:continue
        label='/'.join(map(str,[order,cohort,'positive' if pos else 'any']));out={'caseCount':len(P.cases),'methods':P.methods,'families':len(P.famlist),'familyPairs':len(P.fmsets),'comparisons':{}}
        print('cohort',label,'methods',len(P.methods),'families',len(P.famlist),flush=True)
        for mode in raw['channels']:
            for met in ('rms','p90','p95','centeredRms'):
                # Fit on RMS only, predeclare scores repeatedly without fitting to tails.
                z=P.calc(mode,met,dofit=not op.no_fit and order==5 and not pos and cohort=='published' and mode in ('fullIncrement','oracleIncrement') and met=='rms')
                out['comparisons'][mode+'/'+met]=z
                if met=='rms':
                    print(mode, 'reliability',z['reliability']['betweenIndependentHalves'],'transfer',(z['consensus/source'] or {}).get('concordance'),'scores',{k:None if r['concordance'] is None else round(r['concordance'],3) for k,r in z['scores'].items()},flush=True)
            out.setdefault('bias',{})[mode]=P.bias(mode)
        out['oracleComparison']={mode:P.oracle_compare(mode,'rms') for mode in ('Increment','State')}
        ans['results'][label]=out
    op.output.write_text(json.dumps(ans,allow_nan=False,sort_keys=True,separators=(',',':'))+'\n')
