#!/usr/bin/env python3
"""Fixed-work transfer of separated precision-sensitive accuracy proxies."""
import argparse,collections as C,gzip,hashlib,importlib.util,itertools,json,math,sys
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
F='erk-accuracy-fixed-rhs-work/'
GEO='erk-accuracy-geometric-continuum-holdout/'
NAT='erk-accuracy-ieee-hardware-roundoff/'
HELPER='erk-accuracy-three-grade-residual-validation/validate.py'
GN=None;S=None;R=None
BASE=('T','L','M','Ainc','AindInc','Astate','AcohState','grid')
# Targets: T,coefficient,arithmetic,grid,input,total
TARGET=(0,1,1,2,2,2,2,3)
NAMES=('leadInc','max3Inc','leadState','max3State','max3StateGrid',
       'max3StateObservedGridInput','oracleRSS5','oracleMax5')
def configure(repo,helper=None,helper_sha=None):
    global GN,S,R
    R=Path(repo).resolve()
    if helper is None:
        p=R/HELPER;s=importlib.util.spec_from_file_location('grade_transfer',p)
        helper=importlib.util.module_from_spec(s);s.loader.exec_module(helper)
        helper_sha=hashlib.sha256(p.read_bytes()).hexdigest()
    assert helper_sha is not None
    GN=helper;GN.configure(R);S=GN.S;S.PIN[HELPER]=helper_sha
def initial_norms(M):
    geo={m['id']:m for m in S.read(GEO+'models.json')}
    nat={m['id']:m for m in S.read(NAT+'models.json')}
    out={}
    for k,m in M.items():
        w=m['physicalWeights']
        for j in m['states']:
            if k in geo:y=geo[k]['states'][j]['y']
            else:
                z=nat[k]['states'][j];assert z['id']==j
                y=z['y']+([z['t']]if m['explicitClock']else [])
            assert len(y)==len(w)
            a=sum(v*Q(x)**2 for x,v in zip(y,w))/sum(w);assert a>0
            out[k,j]=math.sqrt(float(a))
    return out
class Weights:
    def __init__(self,key):
        D={};self.leaf=np.array([D.setdefault(k,len(D))for k in key])
        self.T=S.Index(list(D));self.N=len(D)
    def get(self,mask):
        i=np.flatnonzero(mask)
        if not len(i):return i,None
        k=self.leaf[i];n=np.bincount(k,minlength=self.N)
        j,w=self.T.weights(n>0);a=np.zeros(self.N);a[j]=w
        z=a[k]/n[k];assert abs(z.sum()-1)<1e-10
        return i,z
def load():
    D=S.read(F+'design.json');Z=S.read(F+'scores.json');L=S.read(F+'observations.json.gz')
    M={z['id']:z for z in D['models']};Z0={z['method']:z for z in D['methods']}
    methods=set(Z0)&set(S.MS);P,ch=GN.profile(methods)
    assert len(methods)==26 and len(M)==9
    for k in sorted(methods):
        assert Z0[k]['literalTableauHash']==S.MS[k]['hash'] and Z0[k]['order']==S.MS[k]['order']
        for q in (24,53):
            v=Z[k]['formats'][str(q)];lo,hi=map(Q,v['leadingConventionalBounds'])
            assert lo<=P[k][q]['leading']*2**q<=hi and P[k][q]['grade']==v['leadingGrade']
    Y0=initial_norms(M);meta={k:dict(id=k,domain=v['domain'],subtype=k,structure=k,source=v['sourceBlock'])for k,v in M.items()}
    K=[];V=[];X=[];keys=[];coverage=C.Counter();details=[]
    for block in L:
        mid=block['id']
        for r in block['rows']:
            k=r['method'];q=r['bits'];i=r['state'];w=r['budget']
            if k not in methods:coverage['outOfCatalogRows']+=1;continue
            assert r['telescopingExact']and q in (24,53)
            d=r['errors'];v=[d[n]for n in ('truncation','coefficient','arithmetic','grid','input','total')]
            assert all(S.good(x)for x in v)
            N=r['steps'];h=Q(r['h']);hh=Q(r['storedStep']);H=Q(M[mid]['horizon'])
            assert N>0 and N*h==H and all(z['completedSteps']==N for z in r['status'].values())
            assert Q(r['stepElapsedError'])==N*hh-H
            G=abs(N*hh-H);coverage['gridZero']+=int(not G);coverage['gridZeroMismatch']+=int(bool(G)!=bool(v[3]))
            m=S.MS[k];p=m['order'];f=m['formats'][q];u=2.0**(-q)
            v0,_=GN.score(P[k][q],hh,N)
            a,b=[float(v0[z][0])for z in ('leading','max3')]
            y=Y0[mid,i]
            x=[N*float(h)**(p+1)*m['relativeLinf'],a,b,N*u*float(hh)*f['K0'],
               math.sqrt(N)*u*float(hh)*f['K0'],math.sqrt(N)*u*y,N*u*y,float(G)]
            assert all(t>0 for t in x[:-1])and x[-1]>=0
            keys.append(S.weight_keys(meta[mid],m,m,p)+(k,))
            K.append((mid,i,w,q,k));V.append(v);X.append(x);details.append((N,str(h),str(hh)))
            coverage['cells']+=1
    assert len(set(K))==len(K)==2496 and all(r[0]>0 for r in details)
    return dict(K=K,V=np.array(V),X=np.array(X),keys=keys,weights=Weights(keys),coverage=dict(coverage),
       model=meta,details=details,methods=sorted(methods),order=np.array([z[4]for z in keys]),
       family=np.array([z[5][0]for z in keys],object),domain=np.array([z[0]for z in keys],object),
       source=np.array([z[6]for z in keys],object),structure=np.array([z[2]for z in keys],object))
class Pairs:
    def __init__(self,B,cross=False):
        self.B=B;K=B['K'];self.cross=cross;I=[];J=[];keys=[]
        if cross:
            z=C.defaultdict(dict)
            for i,(m,j,w,q,k)in enumerate(K):
                z[m,j,w,k][q]=i
            for a,b in sorted(z.items()):
                assert set(b)=={24,53}
                i,j=b[24],b[53];assert B['details'][i][:2]==B['details'][j][:2]
                I.append(i);J.append(j);keys.append(B['keys'][i])
        else:
            z=C.defaultdict(list)
            for i,m in enumerate(K):z[m[:4],B['order'][i]].append(i)
            for (m,p),v in sorted(z.items()):
                for i,j in itertools.combinations(v,2):
                    if B['family'][i]==B['family'][j]:continue
                    I.append(i);J.append(j)
                    mid=K[i][0];keys.append(S.weight_keys(B['model'][mid],S.MS[K[i][4]],S.MS[K[j][4]],int(p)))
        self.I=np.array(I);self.J=np.array(J);self.W=Weights(keys);self.keys=keys
        self.all=np.ones(len(I),bool)
        self.domain=B['domain'][self.I];self.source=B['source'][self.I];self.structure=B['structure'][self.I]
        self.f1=B['family'][self.I];self.f2=B['family'][self.J]
        self.order=B['order'][self.I];self.q=np.array([K[i][3]for i in self.I]);self.budget=np.array([K[i][2]for i in self.I])
        self.shift=29 if cross else 0
    def fam(self,f):return(self.f1==f)|(self.f2==f)
    def families(self,mask):return sorted(set(self.f1[mask])|set(self.f2[mask]))
    def subsets(self):
        z={'all':self.all}
        for name,a in [('budget',self.budget),('order',self.order),('source',self.source)]+([]if self.cross else [('q',self.q)]):
            for v in sorted(set(a)):z[name+'='+str(v)]=a==v
        return z
    def metric(self,V,X,mask):
        V=np.asarray(V);X=np.asarray(X)
        I,J=self.I,self.J
        good=(V[I]>0)&(V[J]>0)&np.all(X[I]>0,axis=1)&np.all(X[J]>0,axis=1)
        i,w=self.W.get(mask&good);den=None;err=None;rank=None
        if len(i):
            A,B=I[i],J[i]
            scale=2**self.shift
            y=np.log2(V[A]/(scale*V[B]))
            x=np.log2(X[A]/(scale*X[B]))
            den=float(w@(y*y));err=w@((y[:,None]-x)**2)
            # For normalized crossover, compare the stored magnitudes after
            # exact binary scaling by 2^29. Never infer tie signs from
            # subtracting nearly equal floating logarithms.
            nn=V[A]!=scale*V[B]
            if np.any(nn):
                zz=np.zeros(len(I),bool);zz[i[nn]]=True
                j,u=self.W.get(zz);A,B=I[j],J[j]
                t=np.sign(V[A]-scale*V[B])
                d=np.sign(X[A]-scale*X[B])
                rank=u@((1+t[:,None]*d)/2)
        return dict(pairs=int(mask.sum()),positive=int(np.sum(mask&good)),den=den,sse=err,rank=rank)
def summarize(v,names):
    return {k:v[k]for k in ('pairs','positive','den')}|{
       'scores':{n:{'skill':float(1-v['sse'][j]/v['den'])if v['den']else None,
                    'rank':float(v['rank'][j])if v['rank']is not None else None}for j,n in enumerate(names)}}
def rss(*args):
    X=np.column_stack(args);return np.sqrt(np.sum(X*X,axis=1))
def total_prediction(B,X):
    V=B['V'];t,l,m,a,au,s,ac,g=X.T
    return np.column_stack([rss(t,l,a),rss(t,m,a),rss(t,l,s),rss(t,m,s),rss(t,m,s,g),
     rss(t,m,s,V[:,3],V[:,4]),rss(*(V[:,j]for j in range(5))),np.max(V[:,:5],axis=1)])
def calibration(B,mask):
    X=B['X'];V=B['V'];W=B['weights'];out=np.zeros(X.shape);fallback=0;support=[]
    for i,j in enumerate(TARGET):
        ok=(X[:,i]>0)&(V[:,j]>0)
        n,w=W.get(mask&ok)
        if len(n):pooled=float(w@(np.log2(V[n,j])-np.log2(X[n,i])))
        else:pooled=0.;fallback+=1
        support.append(len(n))
        for p in sorted(set(B['order'])):
            q=B['order']==p;n,w=W.get(mask&ok&q)
            if len(n):a=float(w@(np.log2(V[n,j])-np.log2(X[n,i])))
            else:a=pooled;fallback+=1
            out[q,i]=X[q,i]*2**a
    return out,fallback,support
def folds_summary(v,names):
    by=C.defaultdict(list)
    for H,f,w in v:by[H].append(w)
    l=[[r for r in z if r['den']is not None and r['den']>0]for z in by.values()]
    l=[r for r in l if r]
    q=[[r for r in z if r['rank']is not None]for z in by.values()];q=[r for r in q if r]
    den=float(np.mean([np.mean([r['den']for r in a])for a in l]))if l else None
    e=np.mean([np.mean([r['sse']for r in a],axis=0)for a in l],axis=0)if l else None
    rank=np.mean([np.mean([r['rank']for r in a],axis=0)for a in q],axis=0)if q else None
    return dict(folds=len(v),groups=len(by),**summarize(dict(pairs=sum(r['pairs']for _,_,r in v),positive=sum(r['positive']for _,_,r in v),den=den,sse=e,rank=rank),names))
def fixed(P):
    B=P.B;X=B['X'];V=B['V'];sub=P.subsets();data={}
    # Include a common arithmetic comparator and all channel scopes.
    for name,j,cols in [('truncation',0,[0]),('coefficient',1,[1,2]),('arithmetic',2,[3,4,5,6]),('grid',3,[7])]:
        data[name]={k:summarize(P.metric(V[:,j],X[:,cols],m),[BASE[i]for i in cols])for k,m in sub.items()}
    Z=total_prediction(B,X)
    data['total']={k:summarize(P.metric(V[:,5],Z,m),NAMES)for k,m in sub.items()}
    return data
def held(P):
    B=P.B;sub=P.subsets();out={}
    for kind in ('domain','source'):
        z=getattr(P,kind);forms=C.defaultdict(list);fback=0;sup=[];nfold=0
        for H in sorted(set(z)):
            h=z==H;structures=set(P.structure[h])
            base=(B[kind]!=H)&~np.isin(B['structure'],list(structures))
            for f in P.families(h):
                mask=base&(B['family']!=f);assert np.any(mask)
                test=h&P.fam(f)
                X,b,s=calibration(B,mask);fback+=b;sup.append(s);nfold+=1
                p=total_prediction(B,X)
                for tag,m in sub.items():
                    q=m&test
                    if np.any(q):forms[tag].append((H,f,P.metric(B['V'][:,5],p,q)))
        out[kind]=dict(folds=nfold,fallback=fback,minTrainingSupport=np.min(sup,axis=0).tolist(),
             result={tag:folds_summary(v,NAMES)for tag,v in forms.items()})
    return out
def main():
    a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);a.add_argument('--expected',type=Path);a.add_argument('--out',type=Path);a.add_argument('--verbose',action='store_true');arg=a.parse_args()
    configure(arg.repo);return run(arg)
def run(arg):
    B=load();out={}
    for k,c in [('withinFormat',False),('normalizedCrossPrecision',True)]:
        P=Pairs(B,c);out[k]=dict(pairCount=len(P.I),fixed=fixed(P),held=held(P))
    rawdata=dict(scope='Fixed-work stored endpoint total-error and precision transfer on existing archives, separated proxies, no new ODE runs.',inputSHA256=S.PIN,
      coverage=B['coverage'],methods=B['methods'],comparisons=out)
    raw=S.canon(rawdata);rec=dict(rawSHA256=hashlib.sha256(raw).hexdigest(),rawBytes=len(raw),gzipBytes=len(gzip.compress(raw,mtime=0)),inputSHA256=S.PIN)
    if arg.expected:assert json.loads(arg.expected.read_bytes())==rec;print('EXPECTED PASS')
    if arg.out:arg.out.write_bytes(gzip.compress(raw,mtime=0)if arg.out.suffix=='.gz'else raw)
    print('RECEIPT '+json.dumps(rec,sort_keys=True,separators=(',',':')))
    if arg.verbose:print('RESULT '+raw.decode().strip())
    else:
        z={k:dict(pairCount=x['pairCount'],fixed={m:{a:v for a,v in d.items()if a=='all'or a.startswith(('budget=','q='))}for m,d in x['fixed'].items()},
           held={m:dict(folds=d['folds'],fallback=d['fallback'],all=d['result']['all'])for m,d in x['held'].items()})for k,x in out.items()}
        print('SUMMARY '+json.dumps(dict(coverage=B['coverage'],comparisons=z),sort_keys=True,separators=(',',':')))
    return rawdata
if __name__=='__main__':main()
