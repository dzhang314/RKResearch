"""Cross-family and cross-ODE-field *log error ratio* predictive skill, not PCA fit.

Baseline predicts equal error magnitudes for any two same-order methods on one
identical ODE/precision/step/channel. Use all ordered orientations symmetrically:
the pair log-ratio has exact zero mean. No units or problem-specific scale fitted.
Discard nonpositive/nonfinite target cells only (document counts); no pseudo-log floor.
Exact zero predictor scores get a separate positivity indicator in calibrated models.
"""
import argparse,gzip,json,math,itertools,sys
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.stats import rankdata
from roundoff_distribution_analysis import bw,merge_scores
from earth_atlas import S as earth_models
from spatial_atmosphere import S as spatial_models

def loadg(p):return json.load(gzip.open(p,'rt'))

class Design:
    def __init__(self,models,methods,base,statics,prec,meshes,positive=False):
        self.keys=[(s['study'],s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group'],s['id']) for s in models]
        self.methods=[m for m in methods if not positive or statics[m,11]['sumB']==1.0]
        self.parents={m:base[m]['family'] for m in self.methods};self.families=sorted(set(self.parents.values()))
        self.pairs=list(itertools.combinations(range(len(self.methods)),2));self.pairs=[(i,j) for i,j in self.pairs if self.parents[self.methods[i]]!=self.parents[self.methods[j]]]
        self.fp=[tuple(sorted((self.parents[self.methods[i]],self.parents[self.methods[j]]))) for i,j in self.pairs];self.fps=sorted(set(self.fp))
        self.q=tuple(prec);self.h=tuple(meshes);self.statics=statics
        self.W=bw(self.keys)[:,None,None,None]*bw([(p,) for p in self.fp])[None,None,None,:]/len(self.q)/len(self.h)
        self.c=np.array([i for i,j in self.pairs]);self.d=np.array([j for i,j in self.pairs])
    def values(self,fn):
        return np.array([[[[float(fn(k[-1],m,q,h)) for m in self.methods] for h in self.h] for q in self.q] for k in self.keys],float)
    def targets(self,E):
        z=np.full(E.shape,np.nan)
        np.log(E,out=z,where=np.isfinite(E)&(E>0))
        y=z[...,self.c]-z[...,self.d]
        return y,{'errorCells':E.size,'exactZeroErrorCells':int((E==0).sum()),'otherNonpositiveOrNonfinite':int((~np.isfinite(E)|(E<0)).sum()),
                  'validPairs':int(np.isfinite(y).sum()),'totalPairs':y.size,
                  'weightedValidFraction':float(np.sum(self.W*np.isfinite(y)))}
    def values_static(self,name):
        return np.array([[self.statics[m,q][name] for m in self.methods] for q in self.q],float)
    def features(self,ns,kind):
        z=[]
        for n in ns:
            v=self.values_static(n)
            if kind=='rank':
                z.append(np.array([rankdata(x)/(len(x)-1) for x in v]))
            elif kind=='log':
                a=np.zeros_like(v);np.log(v,out=a,where=v>0);z.append(a)
                if np.any(v==0):z.append((v>0).astype(float))
            else:raise ValueError(kind)
        a=np.stack(z,axis=-1)
        return a[:,self.c,:]-a[:,self.d,:]
    def raw_ratio(self,name):
        a=self.values_static(name);z=np.full_like(a,np.nan);np.log(a,out=z,where=a>0)
        return (z[:,self.c]-z[:,self.d])[None,:,None,:]
    def hierarchy(self):
        a,b=self.values_static('Q1'),self.values_static('Q2');q=np.where(a>0,a,b);grade=np.where(a>0,1,np.where(b>0,2,0));z=np.full_like(q,np.nan);np.log(q,out=z,where=q>0)
        p=z[:,self.c]-z[:,self.d];p[grade[:,self.c]!=grade[:,self.d]]=np.nan
        return p[None,:,None,:]
    def score(self,y,p,W=None):
        if W is None:W=self.W
        p=np.broadcast_to(p,y.shape);u=np.isfinite(y);v=u&np.isfinite(p)
        w=W*v;den=float(w.sum())
        if not den:return None
        er=np.where(v,y-p,0);yy=np.where(v,y,0);zero=np.sum(w*yy*yy);sse=np.sum(w*er*er)
        return {'skill':float(1-sse/zero) if zero else None,'rmseLogRatio':float(math.sqrt(sse/den)),
                'baselineRmsLogRatio':float(math.sqrt(zero/den)),'weightCoverageAmongValid':float(den/np.sum(W*u)),'testPairCells':int((v&(W>0)).sum())}
    def detail(self,y,p):
        p=np.broadcast_to(p,y.shape)
        z=self.score(y,p)
        if z is None:return z
        z['bySource']={s:self.score(y,p,self.W*np.array([k[0]==s for k in self.keys])[:,None,None,None]) for s in sorted({k[0] for k in self.keys})}
        z['byBits']={q:self.score(y,p,self.W*np.array([r==q for r in self.q])[None,:,None,None]) for q in self.q}
        fam=[]
        for f in self.families:
            ii=np.array([f not in pp for pp in self.fp]);neww=bw([(pp,) for pp,z0 in zip(self.fp,ii) if z0]);W=bw(self.keys)[:,None,None,None]*neww[None,None,None,:]/len(self.q)/len(self.h)
            rr=self.score(y[...,ii],p[...,ii],W)
            if rr and rr['skill'] is not None:fam.append(rr['skill'])
        z['leaveFamilySensitivity']=[min(fam),max(fam)] if fam else None
        for label,ix in [('leaveSourceSensitivity',0),('leaveDomainSensitivity',1),('leaveSubtypeSensitivity',2)]:
            rr=[]
            for a in set(k[ix] for k in self.keys):
                ii=np.array([i for i,k in enumerate(self.keys) if k[ix]!=a])
                if not len(ii):continue
                W=bw([self.keys[i] for i in ii])[:,None,None,None]*bw([(v,) for v in self.fp])[None,None,None,:]/len(self.q)/len(self.h)
                p0=self.score(y[ii],p[ii],W)
                if p0 and p0['skill'] is not None:rr.append(p0['skill'])
            z[label]=[min(rr),max(rr)] if rr else None
        return z
    def fit(self,y,X,ix):
        """Fit separate format slopes pooling meshes; no test family outcomes or ODE-group outcomes."""
        P=np.full_like(y,np.nan);g=[k[ix] for k in self.keys];groups=sorted(set(g));rankDef=0
        if len(groups)<2:return None
        for s in groups:
            tr=np.array([i for i,k in enumerate(g) if k!=s]);te=np.array([i for i,k in enumerate(g) if k==s]);cw=bw([self.keys[i] for i in tr])
            for pairFamily in self.fps:
                good=np.array([not(set(t)&set(pairFamily)) for t in self.fp]);testing=np.array([i for i,t in enumerate(self.fp) if t==pairFamily])
                assert not any(set(self.fp[i])&set(pairFamily) for i in np.where(good)[0])
                trainSets=[t for t,b in zip(self.fp,good) if b];wf=bw([(p,) for p in trainSets])
                if not len(wf):continue
                for j,q in enumerate(self.q):
                    obs=y[tr,j,:,:][...,good];valid=np.isfinite(obs);W=cw[:,None,None]*wf[None,None,:]*valid/len(self.h)
                    target=np.where(valid,obs,0)
                    n=W.sum(axis=(0,1));m=(W*target).sum(axis=(0,1));avg=np.divide(m,n,out=np.zeros_like(m),where=n>0)
                    a=X[j,good,:];sr=np.sqrt(n)
                    c,_,rank,_=np.linalg.lstsq(a*sr[:,None],avg*sr,rcond=None)
                    rankDef+=rank<a.shape[1]
                    pr=X[j,testing,:]@c
                    for k in te:P[k,j,:,testing]=np.broadcast_to(pr[:,None],(len(testing),len(self.h)))
        out=self.detail(y,P)
        out['rankDeficientFits']=int(rankDef)
        return out
    def study(self,E,unscaled,configs,relative_hierarchy=False):
        y,counts=self.targets(E);out={'targetCounts':counts,'uncalibrated':{},'calibrated':{}}
        for name in unscaled:out['uncalibrated'][name]=self.detail(y,self.raw_ratio(name))
        if relative_hierarchy:out['uncalibrated']['leadingNonzeroSameGradeOnly']=self.detail(y,self.hierarchy())
        for typ,cols in configs.items():
            for code in ('log','rank'):
                X=self.features(cols,code)
                for typ0,ix in [('source',0),('domain',1)]:
                    r=self.fit(y,X,ix)
                    out['calibrated'][typ+'/'+code+'/holdout-'+typ0]=r
        return out

def report(name,z):
    fmt=lambda r:None if r is None else (round(r['skill'],4) if r['skill'] is not None else None,round(r['weightCoverageAmongValid'],4))
    print(name,z['targetCounts'],flush=True)
    print(' fixed',{k:fmt(v) for k,v in z['uncalibrated'].items()},flush=True)
    print(' fitted',{k:fmt(v) for k,v in z['calibrated'].items()},flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tables-dir',type=Path,required=True);p.add_argument('--atlas-dir',type=Path,required=True);p.add_argument('--earth',type=Path,required=True);p.add_argument('--spatial',type=Path,required=True);p.add_argument('--constant',type=Path,required=True);p.add_argument('--theory',type=Path,required=True);p.add_argument('--distributions',nargs='+',type=Path);p.add_argument('--scales',nargs='+',type=Path,help='contextual diagnostic scale receipts, not intrinsic predictors');p.add_argument('--output',type=Path,required=True);op=p.parse_args()
    sys.path[:0]=[str(op.tables_dir.resolve())];static,base=merge_scores(op.tables_dir,op.constant,op.theory)
    methods=[m for m,v in base.items() if v['order']==5 and v['group']=='published'];models=[];raw={}
    for m in methods:
        for q in (11,24,53):static[m,q].update({'relativeMax':base[m]['relativeTreeLinf'],'treeL2':base[m]['treeL2'],'chain':base[m]['chainError'],'Q1':base[m][f'roundedConsistency{q}'],'Q2':base[m][f'roundedOrder2{q}']})
    def ingest(src,meta,z):
        for s in meta:
            if s['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer'):models.append(dict(s,study=src))
        for r in z['data']:raw[tuple(r[:3])]=r
    ingest('earth',earth_models,loadg(op.earth));ingest('spatial',spatial_models,loadg(op.spatial));ingest('atlas',json.loads((op.atlas_dir/'catalog.json').read_text()),loadg(op.atlas_dir/'aggregates.json.gz'))
    out={'definition':'1−weighted SSE(log actual error ratio−predicted log ratio)/weighted SSE(log actual error ratio), baseline ratio1, same method order/scientific case/format/mesh/channel','nMethods':len(methods),'nFamilies':len(set(base[m]['family'] for m in methods)),'nPriorModels':len(models),'studies':{}}
    core=['relativeMax','Q1','sumB'];more=['relativeMax','treeL2','Q1','Q2','sumB','pathMajorant']
    for ch,j,qs,fix,cfg in [
        ('trunc',4,[53],['relativeMax','treeL2','chain'],{'one':['relativeMax'],'treePair':['relativeMax','treeL2'],'three':core,'six':more}),
        ('coeff',5,[11,24,53],['Q1','Q2'],{'one':['Q1'],'leak12':['Q1','Q2'],'three':core,'six':more}),
        ('arithPointMedian',7,[11,24,53],['sumB','bL2','pathMajorant','theory/smallStepWithOracle'],{'one':['sumB'],'bL2':['bL2'],'energy':['theory/smallStepWithOracle'],'three':core,'six':more})]:
        D=Design(models,methods,base,static,qs,('median-4',));E=D.values(lambda k,m,q,h:raw[k,m,q][j]);z=D.study(E,fix,cfg,relative_hierarchy=ch=='coeff');out['studies'][ch]=z;report(ch,z)
    if op.distributions:
        cat=[];tab={}
        for path in op.distributions:
            z=loadg(path);cat.extend(z['models']);rms=z['statistics'].index('rms')
            for a in z['data']:tab[tuple(a[:5])]=a[5][rms]
        assert len({s['id'] for s in cat})==len(cat)
        out['nDistributionModels']=len(cat)
        rho={};coef={}
        if op.scales:
            for path in op.scales:rho.update(json.loads(path.read_text())['scales'])
            from tables import load
            th=json.loads(op.theory.read_text())
            for m,v in load().items():
                A,b=v['tab'];ss=th[m]['rms']
                coef[m]=(ss['outputEnergy']**2,ss['bNorm2Energy']**2,ss['stageAddEnergy']**2,float(sum(w*w for row,w in zip(A,b) if sum(row)!=0)))
            def context(k,m,q,h):
                a,b,c,d=coef[m];x,t=rho[k][str(q)]
                return math.sqrt((a+b+(h!='base')+c*x+d*t)/6)
        for chan in ('fullIncrement','oracleIncrement','fullState','oracleState'):
            for pos in (False,True):
                D=Design(cat,methods,base,static,(11,24,53),('base','tenth'),positive=pos)
                E=D.values(lambda k,m,q,h:tab[k,m,q,h,chan])
                z=D.study(E,['sumB','bL2','theory/smallStepWithOracle','theory/outputEnergy','constantRMS'],{'one':['sumB'],'bL2':['bL2'],'energy':['theory/smallStepWithOracle'],'twoEnergy':['theory/outputEnergy','theory/stageAddEnergy'],'constant':['constantRMS']})
                if rho and chan in ('fullIncrement','oracleIncrement'):
                    y,_=D.targets(E);pred,_=D.targets(D.values(context));z['contextualNoFit']=D.detail(y,pred)
                key=chan+('/positive' if pos else '/all');out['studies'][key]=z;report(key,z)
    # Equal channel variance weighting for original all-74 study, not PCA/equal natural magnitudes.
    out['macroOriginalThreeScoreR2']={}
    for c in ('log','rank'):
        for g in ('source','domain'):
            n='one/'+c+'/holdout-'+g
            vals=[out['studies'][k]['calibrated'][n]['skill'] for k in ('trunc','coeff','arithPointMedian')]
            out['macroOriginalThreeScoreR2'][c+'/'+g]=float(np.mean(vals))
    op.output.write_text(json.dumps(out,sort_keys=True,allow_nan=False,separators=(',',':'))+'\n')
