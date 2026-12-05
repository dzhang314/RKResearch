"""Descriptive paired analysis across the fixed-clock method panel.
The six optimized and six rational variants are *not* independent method
construction families; no artificial family generalization significance claims.
"""
from pathlib import Path
from collections import Counter
import argparse,json,gzip,math,itertools,statistics,random
import numpy as np
from scipy.stats import rankdata
import gmpy2 as G
from tableaux import load,sweep,roundT,BITS
def wgt(keys):
    keys=list(keys);k=[Counter(r[:i] for r in set(x[:i+1]for x in keys))for i in range(len(keys[0]))];rep=Counter(keys)
    w=np.array([1/(rep[r]*math.prod(k[i][r[:i]]for i in range(len(r))))for r in keys]);return w/w.sum()
def wquant(z,w,q=(.1,.5,.9)):
    w=np.broadcast_to(w,z.shape).ravel();z=np.asarray(z).ravel();ok=np.isfinite(z)&(w>0);z=z[ok];w=w[ok]
    if not len(z):return [None]*len(q)
    ii=np.argsort(z);z,w=z[ii],w[ii];F=(np.cumsum(w)-w/2)/w.sum();return list(map(float,np.interp(q,F,z)))
def geo(z,w):
    w=np.broadcast_to(w,z.shape);v=np.isfinite(z)&(z>0);x=np.zeros_like(z);np.log(z,out=x,where=v);ww=w*v;den=ww.sum()
    return None if not den else float(np.exp(np.sum(ww*x)/den))
def compare(a,b,w):
    w=np.broadcast_to(w,a.shape);ok=np.isfinite(a)&np.isfinite(b)&(a>0)&(b>0);ww=w*ok;z=np.ones_like(a);np.divide(a,b,out=z,where=ok)
    return {'geoRatio':geo(z,np.where(ok,w,0)), 'ratioQuantiles':wquant(z,np.where(ok,w,0)),
            'lowerFraction':float(np.sum(ww*(a<b))/ww.sum()),'equalFraction':float(np.sum(ww*(a==b))/ww.sum()),
            'coverage':float(ww.sum()/w.sum())}
def exact_scores(T):
    ss={}
    def power(x):
        a,b=abs(int(x.numerator)),int(x.denominator)
        return a and a&(a-1)==0 and b&(b-1)==0
    A,b=T
    for q in BITS:
        # Deterministic constant-slope calibration, same q-rounded tableau;
        # all mantissas if q<=16, otherwise uniform random sample without replacement.
        t=roundT(T,q);bw=[v for v in t[1]if v];N=1<<(q-1);k=range(N,2*N)if q<=16 else random.Random(715+q).sample(range(N,2*N),8192)
        with G.context(precision=q,round=G.RoundToNearest):
            den=G.mpfr(N);bq=list(map(G.mpfr,bw));x=[G.mpfr(v)/den for v in k];y=[sum((w*z for w in bq),G.mpfr(0))for z in x]
        with G.context(precision=3*q+128):
            S=sum(bw);err=[float((v-G.mpfr(S)*w)*(2*N)/w)for v,w in zip(y,x)]
        const=math.sqrt(statistics.mean(z*z for z in err))
        outE=sum(v*v for v in b if not power(v))+sum(sum(b[:i+1])**2 for i in range(1,len(b)) if b[i])
        stageE=sum(v*v for i,v in enumerate(b) if any(A[i]))
        storeE=sum(v*v for v in b)
        ss[q]={'bL2':math.sqrt(float(storeE)),'outputEnergy':math.sqrt(float(outE)),
               'stageEnergy':math.sqrt(float(stageE)), 'smallStepOracleEnergy':math.sqrt(float(outE+stageE+storeE)),
               'constantMantissaRMS':const}
    return ss
class Panel:
    def __init__(self,raw,methods):
        self.rows={tuple(r[:5]):r for z in raw for r in z['data']};self.methods=list(methods)
        self.meta={s['id']:s for z in raw for s in z['models']};self.keys=[]
        for s in self.meta.values():self.keys.append((s['study'],s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group'],s['id']))
        assert len(self.meta)==len(self.keys);self.c=[k[-1]for k in self.keys];self.q=BITS;self.h=('base','small')
        self.channels=raw[0]['channels'];self.stats=raw[0]['statistics']
        self.w=wgt(self.keys)[:,None,None]/len(self.q)/len(self.h)
        self.refs=[r for z in raw for r in z['reference']]
    def array(self,chan,what='rms'):
        def get(c,m,q,h):
            r=self.rows.get((c,m,q,h,chan))
            if r is None:return float('nan')
            if what=='rmsFirst':return r[8]
            if what=='rmsSecond':return r[9]
            return r[7][self.stats.index(what)]
        return np.array([[[[get(c,m,q,h)for m in self.methods]for h in self.h]for q in self.q]for c in self.c],float)
    def weights(self,case=None,bit=None,mesh=None):
        a=self.w
        if case is not None:a=a*np.array([k[0]==case for k in self.keys])[:,None,None]
        if bit is not None:a=a*np.array([q==bit for q in self.q])[None,:,None]
        if mesh is not None:a=a*np.array([h==mesh for h in self.h])[None,None,:]
        return a
    def summary(self,chan,stat):
        X=self.array(chan,stat);out={};a=self.methods.index('classical');b=self.methods.index('three-eighths')
        for j,m in enumerate(self.methods):
            E=X[...,j];zz={}
            for typ,ik in [('all',None)]+[(f'q{q}',q)for q in self.q]:
                w=self.weights(bit=ik);t={'geoNormalized':geo(E,w),'vsClassical':compare(E,X[...,a],w),'vsThreeEighths':compare(E,X[...,b],w)}
                if m.startswith('rational-'):
                    ref=self.methods.index(m[len('rational-'):]);t['vsOwnOptimum']=compare(E,X[...,ref],w)
                zz[typ]=t
            out[m]=zz
        return out
    def signs(self,z,ids):
        return np.stack([np.sign(z[...,i]-z[...,j])for i,j in ids],axis=-1)
    def rel(self,chan,stat='rms'):
        # Pairwise reliability across independent half ensembles. No artificial
        # independence of method variants or q/h repeats is claimed.
        E=self.array(chan,stat);A=self.array(chan,'rmsFirst');B=self.array(chan,'rmsSecond')
        out={}
        for label,M in [('all',self.methods),('original',[m for m in self.methods if not m.startswith('rational-')])]:
            ids=[(self.methods.index(i),self.methods.index(j))for i,j in itertools.combinations(M,2)];a=self.signs(A,ids);b=self.signs(B,ids);y=self.signs(E,ids)
            ww=np.broadcast_to(self.w[...,None],a.shape)/len(ids)
            ok=np.isfinite(a)&np.isfinite(b)&(a!=0)&(b!=0);w=ww*ok
            ratios=[np.divide(E[...,i],E[...,j],out=np.full_like(E[...,i],np.nan),where=(E[...,i]>0)&(E[...,j]>0))for i,j in ids]
            z=np.stack(ratios,axis=-1);d=np.maximum(z,1/z)
            out[label]={'halvesAgreement':float(np.nansum(w*(1+a*b)/2)/w.sum()),'betweenMethodRatio':wquant(d,ww)}
        return out
    def rank(self,chan,scores,leak):
        E=self.array(chan);out={}
        for label,M in [('all',self.methods),('original',[m for m in self.methods if not m.startswith('rational-')])]:
            ids=[(self.methods.index(i),self.methods.index(j))for i,j in itertools.combinations(M,2)]
            y=self.signs(E,ids);w=np.broadcast_to(self.w[...,None],y.shape)/len(ids);ok=np.isfinite(y)&(y!=0);w*=ok
            def score(z):return float(np.nansum(w*(1+y*z)/2)/w.sum())
            if chan=='coefficient':
                pred=[];actualSame=[];logratio=[]
                for q in self.q:
                    k=[leak[m][str(q)]['leadingGrade']for m in self.methods];mags=[float(G.mpq(leak[m][str(q)]['normalizedConventionalMax'][n-1]))for m,n in zip(self.methods,k)]
                    a=[];same=[];rr=[]
                    for i,j in ids:
                        u,v=k[i],k[j];s=np.sign((v-u) if u!=v else mags[i]-mags[j]);a.append(s);same.append(u==v);rr.append(math.log(mags[i]/mags[j])if u==v else 0.)
                    pred.append(a);actualSame.append(same);logratio.append(rr)
                z=np.array(pred)[None,:,None,:];sm=np.array(actualSame)[None,:,None,:]
                unc=[np.log(E[...,i]/E[...,j])for i,j in ids];v=np.stack(unc,axis=-1);p=np.array(logratio)[None,:,None,:]
                W=np.broadcast_to(self.w[...,None],v.shape)/len(ids)*sm;good=np.isfinite(v);W=W*good;v=np.where(good,v,0)
                rs=float(1-np.sum(W*(v-p)**2)/np.sum(W*v*v))
                out[label]={'gradeThenMagnitudeConcordance':score(z),'sameGradeLogRatioR2':rs,'sameGradeCoverage':float(W.sum()/np.sum(np.broadcast_to(self.w[...,None],v.shape)/len(ids)*good))}
            else:
                res={}
                for col in next(iter(scores.values()))[self.q[0]]:
                    z=np.array([[np.sign(scores[self.methods[i]][q][col]-scores[self.methods[j]][q][col])for i,j in ids]for q in self.q])[None,:,None,:]
                    res[col]=score(z)
                out[label]=res
        return out
    def scaling(self,leak):
        A=self.array('coefficient');r=A[:,:,1,:]/A[:,:,0,:];rr=np.empty_like(r)
        for k,sid in enumerate(self.c):
            s=self.meta[sid]
            for j,q in enumerate(self.q):
                with G.context(precision=q):
                    h=G.mpq(G.mpfr(G.mpq(s['h'])));h2=G.mpq(G.mpfr(G.mpq(s['h'])*G.mpq(9,80)))
                for i,m in enumerate(self.methods):rr[k,j,i]=float(h2/h)**(leak[m][str(q)]['leadingGrade']-1)
        g=np.array([[leak[m][str(q)]['leadingGrade']for m in self.methods]for q in self.q]);w=self.w[:,:,0,None]*2/len(self.methods)
        out={}
        for i in (1,2,3):out[str(i)]={'observedOverLeadingScale':wquant(r/rr,w*(g[None,:,:]==i)), 'estimatedLeakScaleRatio':wquant(r,w*(g[None,:,:]==i))}
        return out
    def bias(self,chan):
        x=self.array(chan);b=self.array(chan,'biasNorm');w=self.w[...,None]/len(self.methods)
        return wquant(np.divide(b,x,out=np.full_like(x,np.nan),where=x>0),w)
    def cov(self):
        x=self.array('coefficient');a=self.array('arithmetic');f=self.array('finite')
        vals=(f*f-x*x-a*a)/(2*x*a);ratio=vals[np.isfinite(vals)]
        assert not len(ratio) or max(abs(ratio))<=1.00000001
        w=self.w[...,None]/len(self.methods)
        return {'coefficientArithmeticNormalizedInnerProduct':wquant(vals,w),
                 'coefficientToArithmetic':wquant(x/a,w)}
    def ranking(self,chan,stat):
        a=self.array(chan,stat);return {f'q{q}':sorted([(m,geo(a[...,i],self.weights(bit=q)))for i,m in enumerate(self.methods)],key=lambda z:z[1]or float('inf'))for q in self.q}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--input',type=Path,nargs='+',required=True);p.add_argument('--optima',type=Path,required=True);p.add_argument('--leakage',type=Path,required=True);p.add_argument('--output',type=Path,required=True);OP=p.parse_args()
    T,META=load(OP.optima);leak=json.load(gzip.open(OP.leakage,'rt'))['leakage'];score={m:exact_scores(t)for m,t in T.items()}
    data=[json.load(gzip.open(z,'rt'))for z in OP.input];allout={'scores':score,'panels':{}}
    for label,raw in [('study'+str(i+1),[x])for i,x in enumerate(data)]+[('all',data)]:
        P=Panel(raw,T);o={'models':len(P.c),'methods':len(T),'referenceMax':max(x['referenceCheck']for x in P.refs),
              'failureRecords':sum(len(x['failures'])for x in P.refs),'smallCoefficientSamples':sum(x['nearZeroCoefficientSamples']for x in P.refs),
              'rms':{},'p95':{},'rank':{},'reliability':{},'rankings':{}}
        for chan in P.channels:
            o['rms'][chan]=P.summary(chan,'rms');o['p95'][chan]=P.summary(chan,'p95');o['reliability'][chan]=P.rel(chan);o.setdefault('biasToRMS',{})[chan]=P.bias(chan)
            o['rankings'][chan]=P.ranking(chan,'rms')
            if chan in ('coefficient','arithmetic','oracleArithmetic','finite','storedFinite'):o['rank'][chan]=P.rank(chan,score,leak)
        o['stepScaling']=P.scaling(leak);o['correlation']=P.cov();allout['panels'][label]=o
        print(label,len(P.c),'models',o['failureRecords'],'failure records',flush=True)
        for q in BITS:
            print('precision',q,flush=True)
            for c in ('coefficient','arithmetic','oracleArithmetic','finite','storedFinite'):
                print(c,o['rankings'][c][f'q{q}'][:3],flush=True)
        print('ranks',o['rank'],flush=True)
    if len(data)==2:
        first,second=[allout['panels'][k]for k in ('study1','study2')];co={}
        for chan in data[0]['channels']:
            z=[]
            for q in BITS:
                a,b=[dict(p['rankings'][chan][f'q{q}'])for p in (first,second)]
                vals=[(1+np.sign(a[m]-a[n])*np.sign(b[m]-b[n]))/2 for m,n in itertools.combinations(T,2)]
                z.append(float(np.mean(vals)))
            co[chan]=z
        allout['sourceRankAgreement']=co
    OP.output.write_text(json.dumps(allout,sort_keys=True,allow_nan=False,separators=(',',':'))+'\n')
