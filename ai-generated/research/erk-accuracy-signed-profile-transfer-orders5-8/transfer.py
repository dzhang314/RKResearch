#!/usr/bin/env python3
"""Independent-source score transfer on existing p5–8 solves; no fits to heldout errors."""
from profiles import *
from collect import B,CV,AT,read,ORDERS
from collections import Counter,defaultdict
from itertools import combinations
import math,argparse,gzip,statistics,ast
# Holdout excludes any old atlas domain in these coarse corresponding source classes.
# This is a preregistered conservative semantic crosswalk, not a score-fit partition.
CROSS={
 'computational mathematics':('computational mathematics',),
 'structural mechanics':('structural mechanics',),
 'circuits and electromechanics':('circuits and electromechanics',),
 'fluid and material evolution':('fluids and dispersive waves','materials and molecular dynamics'),
 'particles and population balance':('ecology and compartment mathematics','chemistry and process engineering'),
 'transport and network dynamics':('network dynamics','fluids and dispersive waves'),
 'ecology':('ecology and compartment mathematics',),
 'mathematical economics':('mathematical economics',),
 'celestial mechanics':('stellar structure','structural mechanics'),
 'ocean, ice and climate':('fluids and dispersive waves','chemistry and process engineering'),
 'land and groundwater hydrology':('chemistry and process engineering','fluids and dispersive waves'),
 'ecosystem biogeochemistry':('ecology and compartment mathematics','chemistry and process engineering'),
 'solid Earth and landscape':('structural mechanics','materials and molecular dynamics','fluids and dispersive waves'),
 'atmospheric processes':('fluids and dispersive waves','chemistry and process engineering'),
 'geophysical fluids, waves and ice':('fluids and dispersive waves','materials and molecular dynamics'),
 'stellar and optical structure':('stellar structure','optics and quantum dynamics'),
 'computational-math':('computational mathematics',),
 'mechanics-materials':('structural mechanics','materials and molecular dynamics'),
 'continuum':('fluids and dispersive waves','materials and molecular dynamics','chemistry and process engineering'),
 'cosmology':('stellar structure',),
 'economics':('mathematical economics',),'network-dynamics':('network dynamics',)
}
def dom(z):return z.get('broad_domain',z['domain'])
def bw(keys):
    keys=list(keys);assert keys
    reps=Counter(keys);k=[Counter(r[:i]for r in set(z[:i+1]for z in keys))for i in range(len(keys[0]))]
    w=np.array([1/(reps[r]*math.prod(k[i][r[:i]]for i in range(len(r))))for r in keys]);return w/w.sum()
def case_key(s):return s['study'],dom(s),s['subtype'],s['structural_key'],s['id']
def pair_key(m,n):return tuple(sorted((INV[m]['family'],INV[n]['family'])))
def sign(a,b):
    scale=np.maximum(np.maximum(abs(a),abs(b)),1e-300);x=(a-b)/scale
    return np.where(abs(x)<=1e-10,0,np.sign(x))
def ratio(a,b):
    out=np.full_like(a,np.nan,dtype=float);l=np.full_like(a,np.nan,dtype=float);r=np.full_like(b,np.nan,dtype=float)
    np.log(a,out=l,where=(a>0)&np.isfinite(a));np.log(b,out=r,where=(b>0)&np.isfinite(b))
    return l-r
def metrics(y,pred,w,wp,deltaOnly=False):
    # y/pr shape (cases, method-pairs, endpoint 2); every pair is inter-family.
    w=w[:,None]*wp[None,:]
    ya,yb=y[...,0],y[...,1];pa,pb=pred[...,0],pred[...,1]
    z=sign(ya,yb);q=sign(pa,pb);valid=np.isfinite(z)&(z!=0)
    ok=valid&np.isfinite(q);w0=w*ok;den=float(w0.sum());total=float((w*valid).sum())
    res={'rank':float(np.sum(w0*(1+np.where(ok,z*q,0))/2)/den)if den else None,
         'rankCoverage':den/total if total else None,'targetTies':int((np.isfinite(z)&(z==0)).sum()),'rankPairCells':int(ok.sum())}
    if not deltaOnly:
        u=ratio(ya,yb);v=ratio(pa,pb);valid=np.isfinite(u);ok=valid&np.isfinite(v);w0=w*ok;den=float(w0.sum());total=float((w*valid).sum())
        yy=np.where(ok,u,0);err=np.where(ok,u-v,0);d=float(np.sum(w0*yy*yy));e=float(np.sum(w0*err*err))
        res.update(logR2=(1-e/d)if d else None,logCoverage=den/total if total else None,
                   validTargetFraction=total,logPairCells=int(ok.sum()),logRMSE=math.sqrt(e/den)if den else None)
    return res
def wrange(values,w):
    v=np.asarray(values,float);ok=np.isfinite(v)
    return {'mean':float(np.sum(w[ok]*v[ok])/w[ok].sum())if w[ok].sum() else None,
            'min':float(v[ok].min())if ok.any()else None,'max':float(v[ok].max())if ok.any()else None}
def kvmeans(v,cases):
    good=np.isfinite(v)
    if not good.any():return dict(mean=None,min=None,max=None)
    ww=bw([case_key(z)for z,b in zip(cases,good)if b]);return wrange(np.asarray(v)[good],ww)
def target_pair(a,ij):return np.array([[a[:,i],a[:,j]]for i,j in ij]).transpose(2,0,1)
def method_scores(r,e,S,P,K,ts):
    chain=next(i for i,t in enumerate(ts)if fac(t)==math.factorial(sum(arities(t)))) # size from vertex counts
    # independent assertion: this is the unique tallest chain.
    assert sum(fac(t)==math.factorial(sum(arities(t)))for t in ts)==1
    a={'relative-max':np.max(abs(r),axis=1),'relative-L2':np.linalg.norm(r,axis=1),
       'conventional-L1':np.sum(abs(e),axis=1),'conventional-L2':np.linalg.norm(e,axis=1),
       'conventional-max':np.max(abs(e),axis=1),'symmetry-L2':np.sqrt((e*e)@np.array([sym(t)for t in ts])),
       'chain':abs(e[:,chain]),'branched-L2':np.linalg.norm(np.delete(e,chain,axis=1),axis=1),
       'scalar-signature-L2':np.linalg.norm(S,axis=1),'scalar-visible-L2':np.linalg.norm(P,axis=1),
       'scalar-invisible-L2':np.linalg.norm(K,axis=1)}
    return a
def contraction(L,r):
    # Numerical finite products, no arbitrary positive score floor. Mark
    # cancellation-sensitive near-zero predictions as unresolved, not zero truth.
    u=np.linalg.norm(L@r.T,axis=0)/math.sqrt(len(L))
    base=np.linalg.norm(L,axis=0)@abs(r.T)/math.sqrt(len(L))
    mask=(base>0)&(u<=1e-12*base)
    return np.where(mask,np.nan,u)
def direction(loss):
    # Entirely unresolved method or all-tied panel gives no direction.
    if np.any(~np.isfinite(loss))or np.max(loss)<=0:return None
    a=loss/np.mean(loss)-1;nn=np.linalg.norm(a)
    return a/nn if nn>1e-10 else None
def gram_source(p,prior,r,co,atlasgrams,principal,missing):
    tr=[]
    for s in prior:
        for k in ('','/1'):
            key=f'p{p}/{s["id"]}{k}'
            if key in atlasgrams.files:Q=atlasgrams[key]
            elif key in missing:
                L=np.array(missing[key]['relativeMap']);z=L.T@L;Q=z/np.trace(z)
                # Independent check using the previously stored principal values.
                pr0=np.linalg.norm(L@r.T,axis=0)/math.sqrt(len(L))
                vv=np.array([principal[str(p)][s['id']+k]['principalMagnitudeAndCancellationRatio'][n][0]for n in METHODS[p]])
                assert np.allclose(pr0,vv,rtol=1e-10,atol=1e-100)
            else:continue
            assert abs(np.trace(Q)-1)<1e-9
            # Q is in relative residual coordinates.
            pr=np.array([principal[str(p)][s['id']+k]['principalMagnitudeAndCancellationRatio'][n][0]for n in METHODS[p]])
            assert len(pr)==len(r);u=direction(pr*pr)
            tr.append(dict(spec=s,regime=k,Q=Q,
                           traceConventional=float(np.dot(np.diag(Q),co*co)),principal=pr,unit=u))
    return tr
def prior_keys(x):return dom(x['spec']),x['spec']['subtype'],x['spec']['duplicate_group'],x['spec']['id'],x['regime']
def empirical_gram(training,r,co,normalization):
    w=bw([prior_keys(x)for x in training]);d=len(co);Q=np.zeros((d,d))
    for v,ws in zip(training,w):
        factor=1 if normalization=='relative'else v['traceConventional']
        Q+=ws*v['Q']/factor
    # Even conventional normalization is evaluated in relative coordinates:
    # Q_r / tr(D Q_r D) and r^T (...) r = e^T Q_c e / tr(Q_c).
    s=np.einsum('ij,jk,ik->i',r,Q,r)
    assert min(s)>=-1e-10*max(s)
    return np.sqrt(np.maximum(s,0))
def prior_response_basis(training,ii):
    z=[]
    for x in training:
        u=direction(x['principal'][ii]**2)
        if u is not None:z.append((x,u))
    w=bw([prior_keys(x)for x,u in z]);M=sum(wj*np.outer(u,u)for (_,u),wj in zip(z,w))
    eig,V=np.linalg.eigh(M);return V[:,::-1],eig[::-1].tolist(),len(z)
def response_transfer(y,principal,train,ii,pairs,wp,cases):
    out={}
    V,eigen,nTrain=prior_response_basis(train,ii)
    d=principal.shape[1];aa=np.array([np.full(d,np.nan)if (u:=direction(v*v))is None else u for v in principal])
    b=np.array([np.full(d,np.nan)if (u:=direction(v*v))is None else u for v in y])
    w=bw([case_key(s)for s in cases])
    for k in range(1,d):
        Q=V[:,:k];z=aa@Q@Q.T
        energy=np.sum((aa@Q)**2,axis=1)
        actual=np.sum((b@Q)**2,axis=1)
        # Hypothetical compression of a *known heldout* principal direction:
        # never a scalar score or a forecast without task information.
        score=metrics(target_pair(y,pairs),target_pair(z,pairs),w,wp,True)
        score.update(principalDirectionEnergy=kvmeans(energy,cases),actualDirectionEnergy=kvmeans(actual,cases))
        out[str(k)]=score
    return dict(trainingStates=nTrain,trainingEigenvalues=eigen,principalInformativeStates=int(np.sum(np.all(np.isfinite(aa),axis=1))),comparison=out)
def family_reconstruction(p,all_names,R,E,co,bench_indices,ij,L,kind,mode):
    # No methods of either test family in training, even if they occur at a
    # different stage number. Optional additional exclusion of stage budget.
    D=R if kind=='relative'else E
    pred={k:[]for k in ('1','2','3','4','all')};retain={k:[]for k in pred};ranks=[];trainingSizes=[]
    for i0,j0 in ij:
        i,j=bench_indices[i0],bench_indices[j0];n,m=all_names[i],all_names[j]
        fam={INV[n]['family'],INV[m]['family']};st={len(INV[n]['tab'][1]),len(INV[m]['tab'][1])}
        # Published-only reports do NOT use synthetic extrapolations to invent
        # generalization. For all-method report, all independent families eligible.
        allowed=[t for t,x in enumerate(all_names)if INV[x]['family']not in fam and
                 (mode!='stage' or len(INV[x]['tab'][1])not in st) and
                 (mode!='published' or INV[x]['group']=='published')]
        if not allowed:
            ranks.append(0);trainingSizes.append(0)
            for k in pred:pred[k].append(np.full((len(L),2),np.nan));retain[k].append(np.full(2,np.nan))
            continue
        V,_=spectrum(D[allowed],[all_names[t]for t in allowed]);train_rank=len(V);ranks.append(train_rank);trainingSizes.append(len(allowed));x=D[[i,j]]
        for k in pred:
            K=train_rank if k=='all'else min(int(k),train_rank);q=V[:K]
            z=x@q.T@q
            energy=np.sum(z*z,axis=1)/np.sum(x*x,axis=1)
            assert max(energy)<1+1e-10 and min(energy)>=0
            retain[k].append(energy)
            rr=z if kind=='relative'else z*co
            pred[k].append(np.array([contraction(a,rr)for a in L]))
    return {k:np.array(v).transpose(1,0,2)for k,v in pred.items()}, {k:np.array(v)for k,v in retain.items()},ranks,trainingSizes
def subset_report(p,ii,names,r,e,co,g,S,P,K,models,L,principal,actual,train,stage=None,published=False):
    N=[names[i]for i in ii];pairs=[(i,j)for i,j in combinations(range(len(ii)),2)if INV[N[i]]['family']!=INV[N[j]]['family']]
    wp=bw([pair_key(N[i],N[j])for i,j in pairs]);perm=[ii[i]for i in range(len(ii))]
    rr,ee,ss,PP,KK=[z[ii]for z in (r,e,S,P,K)]
    y=actual[:,ii];pr=principal[:,ii];Y=target_pair(y,pairs);PR=target_pair(pr,pairs)
    allscore=method_scores(rr,ee,ss,PP,KK,TR[p])
    pred={}
    def add(k,a):
        if a.ndim==1:a=np.broadcast_to(a[None,:],y.shape)
        pred[k]=target_pair(a,pairs)
    for k,v in allscore.items():add(k,v)
    add('full-principal',pr)
    add('scalar-projected-principal',np.array([contraction(a,PP*co)for a in L]))
    add('scalar-kernel-principal',np.array([contraction(a,KK*co)for a in L]))
    for norm in ('relative','conventional'):
        v=empirical_gram(train,rr,co,norm);add('atlas-Gram-'+norm,v)
        # Each test source excludes any semantically corresponding prior atlas domain.
        A=[]
        for sp in models:
            exclude=CROSS[dom(sp)];assert exclude
            eligible=[z for z in train if dom(z['spec']) not in exclude];assert eligible
            A.append(empirical_gram(eligible,rr,co,norm))
        add('domain-excluded-atlas-Gram-'+norm,np.array(A))
    heldout={}
    mode='published'if published else 'stage'if stage is not None else 'all'
    for kind in ('relative','conventional'):
        pt,retain,rs,ns=family_reconstruction(p,names,r,e,co,ii,pairs,L,kind,mode)
        state={}
        for k,v in pt.items():
            key=f'family-heldout-{kind}-{k}';pred[key]=v
            m=retain[k];good=np.isfinite(m)
            state[k]=dict(descriptorEnergy=float(np.sum(wp[:,None]*np.where(good,m,0))/(np.sum(wp[:,None]*good)))if good.any()else None,
                          minimumMethodEnergy=float(np.nanmin(m))if good.any()else None,availableRankRange=[min(rs),max(rs)])
        heldout[kind]=dict(trainRankRange=[min(rs),max(rs)],trainSizeRange=[min(ns),max(ns)],reconstruction=state)
    reports={}
    hasactual=np.array([z['actual']is not None for z in models]);assert np.any(hasactual);all0=[i for i,ok in enumerate(hasactual)if ok]
    for label,jj in [('allActual',all0),('allPrincipal',list(range(len(models))))]+[(s,[i for i,z in enumerate(models)if z['study']==s])for s in sorted({z['study']for z in models})]:
        s=[models[i]for i in jj];w=bw([case_key(z)for z in s]);useactual=label=='allActual'or (label not in ('allPrincipal','new-principal-only'))
        target=Y[jj]if useactual else PR[jj]
        reports[label]={k:metrics(target,v[jj],w,wp)for k,v in pred.items()}
    # Completely unseen atlas-to-source response geometry only; use actual
    # step errors for 45 external cases, not a new numerical solve.
    transfer=response_transfer(y[all0],pr[all0],train,ii,pairs,wp,[models[j]for j in all0])
    sensitivity={}
    for key in ('relative-max','conventional-L2','relative-L2','scalar-signature-L2','scalar-projected-principal','atlas-Gram-relative','atlas-Gram-conventional','full-principal','family-heldout-relative-3','family-heldout-conventional-3'):
        rows={}
        for domain in set(dom(models[i])for i in all0):
            jj=[i for i in all0 if dom(models[i])!=domain];w=bw([case_key(models[i])for i in jj]);rows[domain]=metrics(Y[jj],pred[key][jj],w,wp)
        sensitivity[key]={k:[min(v[k]for v in rows.values()if v[k]is not None),max(v[k]for v in rows.values()if v[k]is not None)]for k in ('rank','logR2')if any(v[k]is not None for v in rows.values())}
    # Verify exact scalar quotient and report problem-class sensitivity.
    classes=defaultdict(list);max_scalar_gap=0.
    for j,sp in enumerate(models):
        M=L[j]*co
        spread=max((float(np.linalg.norm(M[:,g0]-M[:,g0[:1]])/max(np.linalg.norm(M),1e-300)) for g0 in g),default=0.)
        hasclock=any('t' in {k.id for k in ast.walk(ast.parse(expr,mode='eval')) if isinstance(k,ast.Name)}
                     for expr in [v for _,v in sp['aux']]+list(sp['equations']))
        scalar=len(sp['variables'])==1 and not hasclock
        chainonly=np.count_nonzero(np.linalg.norm(M,axis=0))<=1
        if scalar:
            assert spread<1e-12,(sp['id'],p,spread)
            max_scalar_gap=max(max_scalar_gap,spread)
        cls='autonomous-scalar'if scalar else 'chain-only'if chainonly else 'vector-or-time-dependent'
        if hasactual[j]:classes[cls].append(j)
    classreport={}
    for cl,jj in classes.items():
        w=bw([case_key(models[j])for j in jj]);keys=('full-principal','scalar-projected-principal','relative-max','relative-L2','conventional-L2','scalar-signature-L2','scalar-visible-L2','scalar-invisible-L2','family-heldout-relative-3')
        classreport[cl]={'models':[models[j]['id']for j in jj],'metrics':{k:metrics(Y[jj],pred[k][jj],w,wp)for k in keys}}
    return {'maximumScalarAritySpread':max_scalar_gap,'structureStrata':classreport,'methods':N,'familyPairCount':len(set(pair_key(N[i],N[j])for i,j in pairs)),'pairCount':len(pairs),'familyReconstruction':heldout,'reports':reports,'responsePCA':transfer,'leaveDomainRange':sensitivity}
def runp(p,D,ag,pa,missing):
    names=METHODS[p];r,e,co,g,S,P,K,*_=principal_arrays(p);L=[np.array(D['jets'][sp['id']][str(p)]['relativeMap'])for sp in D['holdout']]
    models=D['holdout'];principal=np.array([contraction(a,r)for a in L]);cached=np.array([D['jets'][sp['id']][str(p)]['principal']for sp in models])
    good=np.isfinite(principal);assert np.allclose(principal[good],cached[good],rtol=1e-12,atol=1e-300)
    actual=np.array([[float(sp['actual']['2'][m][0])if sp['actual'] is not None and not sp['actual']['2'][m][1]else np.nan for m in names]for sp in models])
    train=gram_source(p,D['training'],r,co,ag,pa,missing)
    known=read(B/'profile-ranks.json')[str(p)]['fixedStabilityPolynomials']
    fixed=[(f'fixed-R-{k+1}',[names.index(m)for m in z['methods']],None,False)for k,z in enumerate(known)]
    out=dict(treeCount=len(TR[p]),scalarSignatureDimension=len(g),actualModels=sum(x['actual']is not None for x in models),principalModels=len(models),
             unresolvedPrincipalCells=int((~np.isfinite(principal)).sum()),zeroPrincipalCells=int((principal==0).sum()),actualFloorCells=int(sum(sp['actual'] is not None and sp['actual']['2'][m][1]for sp in models for m in names)),trainingStates=len(train),panels={})
    for key,ii,st,pu in [('all',list(range(len(names))),None,False),('published',[i for i,m in enumerate(names)if INV[m]['group']=='published'],None,True)]+[(f'stages-{s}',[i for i,m in enumerate(names)if len(INV[m]['tab'][1])==s],s,False)for s in sorted({len(INV[m]['tab'][1])for m in names})]+fixed:
        if len(ii)<2 or len({INV[names[i]]['family']for i in ii})<2:continue
        o=subset_report(p,ii,names,r,e,co,g,S,P,K,models,L,principal,actual,train,st,pu)
        out['panels'][key]=o
        z=o['reports']['allActual'];print('p',p,key,len(ii),'actual',[(k,round(z[k]['rank'],5)if z[k]['rank'] is not None else None,round(z[k]['logR2'],5)if z[k]['logR2'] is not None else None,round(z[k]['logCoverage'],5)if z[k]['logCoverage'] is not None else None)for k in ('relative-max','relative-L2','conventional-L2','scalar-signature-L2','scalar-projected-principal','atlas-Gram-relative','atlas-Gram-conventional','domain-excluded-atlas-Gram-relative','full-principal','family-heldout-relative-3','family-heldout-conventional-3')],flush=True)
        if key=='all':
            print(' PCA actual heldout energy',[(k,x['principalDirectionEnergy']['mean'],x['actualDirectionEnergy']['mean'])for k,x in o['responsePCA']['comparison'].items()],flush=True)
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--jets',type=Path,default=B/'holdout-jets.json.gz');p.add_argument('--output',type=Path,default=B/'transfer.json.gz');op=p.parse_args()
    D=read(op.jets);ag=np.load(CV/'atlas-grams.npz');pa=read(CV/'principal-atlas.json');missing=read(B/'training-missing-jets.json.gz');out={}
    for p in ORDERS:
        out[str(p)]=runp(p,D,ag,pa,missing)
    with gzip.GzipFile(op.output,'wb',mtime=0)as f:f.write(json.dumps(out,separators=(',',':'),allow_nan=False,sort_keys=True).encode())
