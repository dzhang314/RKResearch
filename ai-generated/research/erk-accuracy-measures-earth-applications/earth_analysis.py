"""Family-ranked Earth-application accuracy and pooled independent-domain matrix completion.
Pass sibling high-order trajectory scores and (optionally) an independent application atlas's compact aggregates.
Report exact-zero outcomes as ties. A leave-family×domain rank-k score is matrix completion, NOT a predictor for a method with no measurements.
"""
import json,gzip,math,itertools,sys,hashlib,argparse,statistics as st
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import numpy as np
from scipy.stats import rankdata
from earth_atlas import S as earth
P=argparse.ArgumentParser();P.add_argument('--scores',type=Path,required=True);P.add_argument('--earth-dir',type=Path,required=True);P.add_argument('--other-dir',type=Path);P.add_argument('--output',type=Path);P.add_argument('--permutations',type=int,default=199);args=P.parse_args()
stats=json.loads(args.scores.read_text());ems={s['id']:s for s in earth};e=args.earth_dir;ef=e/'earth-aggregates.json.gz'
def rv(n):return float(f'{n:.10g}')
if not ef.exists():
    A=[];ref={};dig=hashlib.sha256();tot=0;floor=0;failed=0
    for s in earth:
        path=e/'cache'/(s['id']+'.json.gz');b=gzip.decompress(path.read_bytes());dig.update(s['id'].encode()+b'\0'+b+b'\0')
        rr,v,low,bad=json.loads(b);tot+=len(rr);floor+=len(low);failed+=len(bad);ref[s['id']]=max(a[2] for a in v),max(a[3] for a in v),max(a[4] for a in v)
        cells=defaultdict(list)
        for row in rr:cells[row[1],row[4]].append(row)
        for (m,q),cells0 in sorted(cells.items()):A.append([s['id'],m,q,len(cells0)]+[rv(st.median(z[j] for z in cells0)) for j in (5,6,7,8,9)])
    eraw={'columns':['id','method','bits','n_successful_local','median_trunc','median_coeff','median_initial','median_arithmetic','median_total'],'data':A,'raw_sha256_uncompressed':dig.hexdigest(),'reference':ref,'nEvaluations':tot,'near_reference_floor':floor,'nonfinite':failed}
    with gzip.GzipFile(ef,'wb',mtime=0) as f:f.write(json.dumps(eraw,separators=(',',':')).encode())
else:eraw=json.load(gzip.open(ef,'rt'))
case={};vals={};alias=set(['goodwin-wage-employment','ramanless-lossy-dimer'])
def collect(suite,A,nm):
    meta={s['id']:s for s in suite}
    for r in A['data']:
        k,m,q=r[:3];s=meta[k]
        if k in alias:continue
        case[k]=(nm,s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group']);vals[k,m,q]=r
collect(earth,eraw,'earth')
if args.other_dir:
    z=args.other_dir
    collect(json.loads((z/'catalog.json').read_text()),json.load(gzip.open(z/'aggregates.json.gz','rt')),'other-applications')
def strat(keys):
    if not keys:return []
    den=[Counter(t[:n] for t in keys).keys() for n in range(1,len(keys[0])+1)]
    res=[1.]*len(keys)
    for n,dd in enumerate(den):
        pref=Counter(k[:-1] for k in dd)
        for i,t in enumerate(keys):res[i]/=pref[t[:n]]
    dup=Counter(keys)
    return np.array([v/dup[t] for v,t in zip(res,keys)])
def sign(x):return (x>0)-(x<0)
def sweep(which,p,channel,md,subset='all',rel=None,omit=None):
    rowids=[k for k,v in case.items() if which in ('both',v[0]) and (not omit or v[1]!=omit)]
    ms=[m for m,s in stats.items() if s['order']==p and (subset=='all' or s['group']=='published')]
    ind={'trunc':4,'coeff':5,'arith':7}[channel]
    arr=[];labs=[];ntot=[];agree=[];resids=[];logcov=[];tiepred=[]
    for k in rowids:
        FAM={}; logs={};nt=0;ng=0;res=[];tie=[]
        for q in ([53] if channel=='trunc' else [11,24,53]):
            for m,n in itertools.combinations(ms,2):
                f=tuple(sorted([stats[m]['family'],stats[n]['family']]))
                if f[0]==f[1]:continue
                a,b=vals[k,m,q][ind],vals[k,n,q][ind];true=sign(a-b)
                if not true:continue
                if rel=='both-zero' and any(stats[h]['roundedConsistency'+str(q)]!=0 for h in (m,n)):continue
                if rel=='equal-positive' and (stats[m]['roundedConsistency'+str(q)]!=stats[n]['roundedConsistency'+str(q)] or stats[m]['roundedConsistency'+str(q)]==0):continue
                L=lambda h,name:stats[h][name.replace('{q}',str(q))]
                if md=='leakage-lex':
                    am=(L(m,'roundedConsistency{q}'),L(m,'roundedOrder2{q}'));bn=(L(n,'roundedConsistency{q}'),L(n,'roundedOrder2{q}'))
                    pred=(am>bn)-(am<bn);pos=False
                else:
                    am,bn=L(m,md),L(n,md);pred=sign(am-bn);pos=min(am,bn,a,b)>0
                ff=(q,f);FAM.setdefault(ff,[]).append((1+true*pred)/2); nt+=1;tie.append(int(not pred))
                if pos: logs.setdefault(ff,[]).append(abs(math.log10(am/bn)-math.log10(a/b)));ng+=1
        if FAM:
            within=lambda Z:float(np.dot(strat([(k[0],k[1]) for k in Z]),[st.mean(t) for t in Z.values()]))
            arr.append(within(FAM));labs.append(case[k]);ntot.append(nt);tiepred.append(st.mean(tie));logcov.append(ng/nt);resids.append(within(logs) if logs else np.nan)
    if not arr:return None
    w=strat(labs);res=np.array(resids);ok=np.isfinite(res)
    return {'concordance':np.dot(w,arr),'unweighted':st.mean(arr),'predictedTiesFractionUnweighted':st.mean(tiepred),'log10AbsoluteRatioError':np.dot(w[ok]/sum(w[ok]),res[ok]) if ok.any() else None,'logRatioCoverage':np.dot(w,logcov),'nModel':len(arr),'nPairPrecisionRpt':sum(ntot),'leaveDomain':[min((np.dot(strat([l for l in labs if l[1]!=g]),[a for a,l in zip(arr,labs) if l[1]!=g]) for g in set(k[1] for k in labs)),default=np.nan),max((np.dot(strat([l for l in labs if l[1]!=g]),[a for a,l in zip(arr,labs) if l[1]!=g]) for g in set(k[1] for k in labs)),default=np.nan)]}
def latent(representation='rank',pgroup='all',scope='both',R=199):
    ms=[m for m,s in stats.items() if pgroup=='all' or s['order']==pgroup];M=len(ms);families=np.array([stats[m]['family'] for m in ms]);orders=np.array([stats[m]['order'] for m in ms]);w=strat([(int(p),f) for p,f in zip(orders,families)])
    Z=[];ids=[];model=[];domains=[];sources=[];chs=[]
    for k,c in case.items():
        if scope not in ('both',c[0]):continue
        for channel,ind,qs in [('trunc',4,[53]),('coeff',5,[11,24,53]),('arith',7,[11,24,53])]:
            for q in qs:
                z=np.array([vals[k,m,q][ind] for m in ms])
                if representation=='log' and min(z)<=0:continue
                for pp in set(orders):
                    ix=orders==pp;wt=w[ix]/sum(w[ix]);y=rankdata(z[ix]) if representation=='rank' else np.log2(z[ix]);y=y-wt@y;d=np.sqrt(wt@(y*y));z[ix]=y/d if d>1e-14 else 0
                if not z.any():continue
                Z.append(z);ids.append((channel,q,*c));model.append(k);domains.append(c[1]);sources.append(c[0]);chs.append(channel)
    Z=np.array(Z).T;v=strat(ids);Y=Z*np.sqrt(w[:,None]*v[None,:]);sig=np.linalg.svd(Y,compute_uv=False)**2;cum=np.cumsum(sig)/sig.sum()
    def cross(vlab):
        # Blocks are whole method families crossed with whole application domains
        # (or independently sourced tranches). Arithmetic and quantization precisions
        # move together so these repeated measurements never leak across a holdout.
        rm=defaultdict(float);den=0;fails=Counter()
        if len(set(vlab))<2:return None
        vl=np.array(vlab)
        for ff in sorted(set(families)):
            u=families!=ff
            for gg in sorted(set(vlab)):
                t=vl!=gg;X=Y[np.ix_(u,t)];U,D,Vh=np.linalg.svd(X,full_matrices=False);L=Y[np.ix_(~u,t)]@Vh.T;H=U.T@Y[np.ix_(u,~t)];HAT=np.zeros((L.shape[0],H.shape[1]));true=Y[np.ix_(~u,~t)]
                den+=np.sum(true*true)
                for j in range(1,min(6,len(D))+1):
                    if D[j-1]>D[0]*1e-12:HAT+=L[:,j-1,None]*H[None,j-1,:]/D[j-1]
                    else:fails[j]+=1
                    rm[j]+=np.sum((true-HAT)**2)
        return {'k1to6Skill':[1-rm[j]/den for j in range(1,7) if j in rm],'rankDeficientFolds':dict(fails)}
    # Parallel analysis destroys coherence across complete physical RHSs, not
    # across mesh, channel or precision; shuffles only within formal order.
    rng=np.random.default_rng(731);samples=[];ix={k:np.where(np.array(model)==k)[0] for k in sorted(set(model))}
    for b in range(R):
        A=Z.copy()
        for k,ii in ix.items():
            p=np.arange(M)
            for oo in set(orders):
                r=np.where(orders==oo)[0];p[r]=rng.permutation(r)
            A[:,ii]=Z[p,:][:,ii]
        sv=np.linalg.svd(A*np.sqrt(w[:,None]*v[None,:]),compute_uv=False)**2;samples.append(sv[:6]/sv.sum())
    return {'methods':M,'models':len(set(model)),'effectiveColumns':len(v),'varianceFraction':(sig/sig.sum())[:6].tolist(),'rank3Cumulative':cum[2],'nAboveRankwise95Perm':int(sum(sig[:6]/sig.sum()>np.quantile(samples,.95,axis=0))) if R else None,'perm95':np.quantile(samples,.95,axis=0).tolist() if R else None,'familyDomainBCV':cross(domains),'familyStudyBCV':cross(sources)}
ans={'earthReferenceSummary':dict(n=len(earth),comparisons=eraw['nEvaluations'],nearFloor=eraw['near_reference_floor'],nonfinite=eraw['nonfinite'],worstTaylor=max(v[0] for v in eraw['reference'].values()),worstDOP=max(v[1] for v in eraw['reference'].values()),hash=eraw['raw_sha256_uncompressed']),'nModelBranches':len(case),'byStudy':{},'latent':{}}
for scope in sorted(set([v[0] for v in case.values()])|{'both'}):
 for p in (5,6,7,8):
    for subset in ('all','published'):
        if subset=='published' and p>6:continue
        out=ans['byStudy'].setdefault(f'{scope}/{p}/{subset}',{})
        for chan,metrics in [('trunc',['chainError','relativeTreeLinf','treeL2','branchedL2']),('coeff',['roundedConsistency{q}','roundedOrder2{q}','leakage-lex']),('arith',['sumB','absolutePathMajorant'])]:
            for m in metrics:out[chan+'/'+m]=sweep(scope,p,chan,m,subset)
        for mode in ('both-zero','equal-positive'):out['coeff/Q2_given_'+mode]=sweep(scope,p,'coeff','roundedOrder2{q}',subset,mode)
for scope in (('earth','both') if args.other_dir else ('earth',)):
 for r in ('rank','log'):
    for p in ('all',5):ans['latent'][f'{scope}/{r}/{p}']=latent(r,p,scope,args.permutations)
def conv(v):
    if isinstance(v,(dict,list,tuple)):return {k:conv(z) for k,z in v.items()} if isinstance(v,dict) else list(map(conv,v))
    if isinstance(v,(np.floating,float)):return float(f'{v:.10g}') if np.isfinite(v) else None
    return v
ans=conv(ans)
if args.output:args.output.write_text(json.dumps(ans,sort_keys=True,indent=1,allow_nan=False)+'\n')
for k,z in ans['byStudy'].items():
    if k.endswith('/5/published') or k.startswith('earth/') and k.endswith('all'):print(k,'trunc',z['trunc/relativeTreeLinf']['concordance'],z['trunc/treeL2']['concordance'],'coeff',z['coeff/roundedConsistency{q}']['concordance'],z['coeff/leakage-lex']['concordance'],'arith',z['arith/sumB']['concordance'],z['arith/absolutePathMajorant']['concordance'])
for k,z in ans['latent'].items():print(k,'frac',z['varianceFraction'],'BCV',z['familyDomainBCV']['k1to6Skill'],'across',z['familyStudyBCV'] and z['familyStudyBCV']['k1to6Skill'])
