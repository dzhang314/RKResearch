"""Tableau-only (zero ODE tests for either held-out family) rank prediction.
No target-dependent hyperparameters or shared training/test constructor families; source or domain folds.
Compare published p5 formulas only. Synthetic mixtures and extrapolation are NOT independent methods here.
"""
from pathlib import Path
import argparse,json,gzip,statistics as st,itertools
from collections import Counter,defaultdict
import numpy as np
from scipy.stats import rankdata
from earth_atlas import S as earth
pp=argparse.ArgumentParser();pp.add_argument('--scores',type=Path,required=True);pp.add_argument('--earth',type=Path,required=True);pp.add_argument('--atlas-dir',type=Path,required=True);pp.add_argument('--extra',nargs=2,action='append',metavar=('METADATA','AGGREGATE'));pp.add_argument('--output',type=Path);args=pp.parse_args()
ss=json.loads(args.scores.read_text());ms=[m for m,s in ss.items() if s['order']==5 and s['group']=='published'];f={m:ss[m]['family'] for m in ms};pairs=[(i,j) for i,j in itertools.combinations(ms,2) if f[i]!=f[j]];ppair=[tuple(sorted((f[i],f[j]))) for i,j in pairs];F=sorted(set(ppair));keys=[];data={}
def ingest(src,meta,raw):
    meta={v['id']:v for v in meta}
    for r in raw['data']:
        k,m,q=r[:3]
        if m not in ms or k in ('goodwin-wage-employment','ramanless-lossy-dimer'):continue
        sp=meta[k];label=(src,sp.get('broad_domain',sp['domain']),sp['subtype'],sp['duplicate_group'],k)
        if label not in keys:keys.append(label)
        data[k,m,q]=r
ingest('earth',earth,json.load(gzip.open(args.earth,'rt')));I=args.atlas_dir
ingest('application-50',json.loads((I/'catalog.json').read_text()),json.load(gzip.open(I/'aggregates.json.gz','rt')))
for n,(m,a) in enumerate(args.extra or []):ingest(f'new-source-{n+1}',json.loads(Path(m).read_text()),json.load(gzip.open(a,'rt')))
def bw(z):
    z=list(z)
    if not z:return np.empty(0)
    gr=[Counter(set(r[:l+1] for r in z)) for l in range(len(z[0]))]
    # Number of distinct children below each prefix. Repeated rows share their final cell weight.
    c=[Counter(t[:-1] for t in a) for a in gr]
    mult=Counter(z)
    w=np.array([1/(np.prod([k[t[:i]] for i,k in enumerate(c)])*mult[t]) for t in z]);return w/w.sum()
static=['relativeTreeLinf','sumB','roundedConsistency{q}','roundedOrder2{q}','treeL2','absolutePathMajorant','chainError']
core=[0,1,2];rich=[0,1,2,3,4,5];richNoTree=[1,2,3,4,5]
def features(Q):
    out=[]
    for q in Q:
        mat=np.array([rankdata([ss[m][col.replace('{q}',str(q))] for m in ms])/(len(ms)-1) for col in static]).T
        out.append(np.array([mat[ms.index(i)]-mat[ms.index(j)] for i,j in pairs]))
    return np.array(out)
def study(channel,drops):
    qvals=[53] if channel=='trunc' else [11,24,53];ix={'trunc':4,'arith':7,'coeff':5}[channel];base={'trunc':0,'arith':1,'coeff':2}[channel]
    # Higher predicted error for i is positive, never reverse labels per ODE.
    A=np.array([[[np.sign(data[k[-1],m,q][ix]-data[k[-1],n,q][ix]) for m,n in pairs] for q in qvals] for k in keys])
    X=features(qvals);configs={'one':[base],'three':core,'six':rich}
    if channel=='coeff':configs['leakage12']=[2,3]
    if channel=='trunc':configs['treeMaxAndL2']=[0,4]
    Z={label:np.zeros_like(A,float) for label in configs};Z['prescribed']=np.broadcast_to(np.sign(X[:,:,base]),A.shape)
    # A priori method ranks come only from the submitted tableaux; no held-out performance is used even to normalize targets.
    parent=np.array(ppair);families=sorted(set(f.values()));ga=[tuple(x[i] for i in drops) for x in keys];groups=sorted(set(ga));rankdef=defaultdict(int);minExamples=1000
    for g in groups:
        ci=np.array([k!=g for k in ga]);ct=np.where(ci)[0];ev=np.where(~ci)[0];wc=bw([keys[c] for c in ct]);Y=A[ct]
        for ff in F:
            it=np.array([not(set(p)&set(ff)) for p in ppair]);ef=np.array([p==ff for p in ppair]);p0=np.where(it)[0];p1=np.where(ef)[0];wf=bw([(ppair[i],) for i in p0]);N=len(qvals)
            minExamples=min(minExamples,len(set(x for p in (ppair[i] for i in p0) for x in p)))
            # Training normal equations pooled over source-independent physical cases; rows with actual ties do not vote.
            ys=np.tensordot(wc,Y[:,:,it],axes=(0,0));inc=np.tensordot(wc,(Y[:,:,it]!=0).astype(float),axes=(0,0))
            for label,cols in configs.items():
                Xt=X[:,it,:][:,:,cols].reshape(-1,len(cols));used=(inc*wf[None,:]).ravel();yy=(np.divide(ys,inc,out=np.zeros_like(ys),where=inc>0)).ravel()
                co,rnk=np.linalg.lstsq(Xt*np.sqrt(used[:,None]),yy*np.sqrt(used),rcond=None)[0:3:2]
                rankdef[label]+=int(rnk<len(cols));pr=X[:,ef,:][:,:,cols]@co
                for c in ev:Z[label][c][:,p1]=pr
    pos=np.array([ss[m]['sumB']==1 and ss[n]['sumB']==1 for m,n in pairs])
    out={}
    for label,Z0 in Z.items():
        v={}
        # Summaries macro-average the crossed outer test blocks; weights do not depend on model fit.
        for select,pa in [('all',np.ones(len(pairs),bool))]+([('both-positive',pos)] if channel=='arith' else []):
            cw=bw(keys);pw=bw([(t,) for t,z in zip(ppair,pa) if z]);W=cw[:,None,None]*pw[None,None,:]/len(qvals)
            ys=A[:,:,pa];pr=Z0[:,:,pa];valid=ys!=0;w=W*valid;w=w/w.sum()
            # Constrain only classification at machine-scale fitted ties.
            ps=np.sign(np.where(abs(pr)<1e-12,0,pr));ok=(1+ys*ps)/2
            cc=float(np.sum(w*ok));mse=float(np.sum(w*(ys-pr)**2));rmse=float(np.sqrt(mse));testBy={}
            for c in sorted(set(k[0] for k in keys)):
                keep=[i for i,k in enumerate(keys) if k[0]==c];ww=w[keep];testBy[c]=float((ww*ok[keep]).sum()/ww.sum())
            robust={}
            for type0,ix0 in [('domain',1),('subtype',2)]:
                vals=[]
                for a in set(k[ix0] for k in keys):
                    keep=[i for i,k in enumerate(keys) if k[ix0]!=a];wnew=bw([keys[i] for i in keep])[:,None,None]*pw[None,None,:]*valid[keep];vals.append((wnew*ok[keep]).sum()/wnew.sum())
                robust[type0]=[min(vals),max(vals)]
            # Delete each held-out constructor from the reported score; no refitting required.
            vals=[]
            for family in families:
                pj=np.array([family not in t for t,z in zip(ppair,pa) if z]);ws=bw([(t,) for t,z in zip([t for t,z in zip(ppair,pa) if z],pj) if z]);wnew=cw[:,None,None]*ws[None,None,:]*valid[:,:,pj];vals.append((wnew*ok[:,:,pj]).sum()/wnew.sum())
            robust['constructor']=[min(vals),max(vals)]
            v[select]=dict(concordance=cc,signMSESkill=1-mse,signPredictionRMSE=rmse,bySource=testBy,leaveOneGroupOutSensitivity=robust,layoutRows=int(valid.sum()),distinctConstructorPairs=len({t for t,z in zip(ppair,pa) if z}),minTrainingFamilies=minExamples)
        out[label]=v
    out['rankdefFolds']=dict(rankdef);return out
if __name__=='__main__':
    ans={'nSystems':len(keys),'nFamilies':len(set(f.values())),'nMethods':len(ms),'methodPairs':len(pairs),'constructorPairs':len(F),'work':{}}
    for gr,cols in [('source',[0]),('domain',[1])]:
        for mode in ('trunc','coeff','arith'):
            d=study(mode,cols);ans['work'][gr+'/'+mode]=d
            print(gr,mode,{k:round(x['all']['concordance'],4) for k,x in d.items() if k!='rankdefFolds'},flush=True)
    def conv(a):
        if isinstance(a,dict):return {k:conv(v) for k,v in a.items()}
        if isinstance(a,(list,tuple)):return [conv(x) for x in a]
        if isinstance(a,(float,np.floating)):return float(f'{a:.10g}')
        return a
    if args.output:args.output.write_text(json.dumps(conv(ans),sort_keys=True,indent=1,allow_nan=False)+'\n')
