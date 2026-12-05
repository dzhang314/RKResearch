#!/usr/bin/env python3
"""Grade-aware intrinsic descriptors and signed reconstruction under two actual meshes.
No RK solves. No held-out method family contributes to a learned descriptor basis."""
from pathlib import Path
import os,sys,math,argparse,json,gzip
from collections import Counter,defaultdict
from itertools import combinations
import numpy as np
import gmpy2 as G
HERE=Path(__file__).resolve().parent
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(HERE.parent/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
import transfer as old
import profiles as prof
from collect import INV,METHODS,ORDERS,read,GAP
from hierarchy import fac,sym,trees,weights
K=(1,2,3,4,'all')
SEPK=(2,4,6,'all')
MESH=(1,2)
def params(m):
    return INV[m]['family'],len(INV[m]['tab'][1])
def normrows(x):return np.linalg.norm(x,axis=1)
def residuals(tabs,p):
    ts=[trees(p+1),trees(p+2)]
    scale=[np.array([fac(t)*sym(t)for t in a],float)for a in ts];exact=[[],[]]
    for tab in tabs:
        W=weights(tab)
        for z,t0 in zip(exact,ts):z.append([fac(t)*W(t)-1 for t in t0])
    R=[np.array(z,float)for z in exact]
    E=[r/c for r,c in zip(R,scale)]
    return exact,R,E,scale
def maps(D,T10,models,p):
    A=[]
    for sp in models:
        n=sp['id'];rec=D['jets'][n]
        a=np.array(rec[str(p)]['relativeMap'])
        b=np.array(rec[str(p+1)]['relativeMap'])if p<8 else np.array(T10['maps'][n]['relativeMap'])
        assert len(a)==len(b)==len(sp['variables'])
        A.append((a,b))
    return A
def scalar_context(x,sc,hs):
    # sc shape (model,2) grade Frobenius norms divided by sqrt(state dimension).
    d=[normrows(z)for z in x]
    S=sc[None,:,:]*np.array([np.ones_like(hs),hs]).transpose(1,2,0)
    # grade magnitudes (dimensionful, comparable after factoring h^(p+1)).
    c0=S[:,:,0,None]*d[0];c1=S[:,:,1,None]*d[1]
    return {'principal':d[0],'next':d[1],'unit-two-grade':np.hypot(*d),
            'context-two-L2':np.hypot(c0,c1),'context-two-L1':c0+c1,'context-two-max':np.maximum(c0,c1)}
def magnitudes(R,L,hs):
    p=[];n=[];full=[];unc=[];coh=[]
    for k,(a,b) in enumerate(L):
        U=a@R[0].T;V=b@R[1].T;d=math.sqrt(len(a))
        x=np.linalg.norm(U,axis=0)/d;y=np.linalg.norm(V,axis=0)/d
        p.append(x);n.append(y)
        q=np.divide(np.sum(U*V,axis=0)/d**2,x*y,out=np.full_like(x,np.nan),where=(x*y>0))
        assert np.nanmax(abs(q),initial=0)<1+1e-10
        coh.append(q)
        v=[];c=[]
        for h in hs[:,k]:
            v0=np.linalg.norm(U+h*V,axis=0)/d
            sc=(np.linalg.norm(a,axis=0)@abs(R[0].T)+h*np.linalg.norm(b,axis=0)@abs(R[1].T))/d
            c.append(np.divide(v0,sc,out=np.zeros_like(v0),where=sc>0))
            v.append(np.where((sc>0)&(v0<=1e-12*sc),np.nan,v0))
        full.append(v);unc.append(c)
    p=np.array(p);n=np.array(n);v=np.array(full).transpose(1,0,2)
    b=np.broadcast_to(p[None,:,:],v.shape);x=hs[:,:,None]*n
    return {'principal-contraction':b,'next-contraction':x,'grade-magnitude-RMS':np.hypot(b,x),'grade-magnitude-sum':b+x,'signed-two-grade':v},np.array(coh),np.array(unc).transpose(1,0,2)
def to_pair(x,pairs,shape):
    # x may be method-only, mesh×case×method or case×method array.
    x=np.asarray(x,float)
    if x.ndim==1:x=np.broadcast_to(x[None,None,:],shape)
    elif x.ndim==2:x=np.broadcast_to(x[None,:,:],shape)
    assert x.shape==shape
    return np.stack([old.target_pair(x[z],pairs)for z in range(len(MESH))])
def logratio(a,b):
    v=np.full_like(a,np.nan,float);w=np.full_like(b,np.nan,float)
    np.log(a,out=v,where=(a>0)&np.isfinite(a));np.log(b,out=w,where=(b>0)&np.isfinite(b))
    return v-w
def slopes(y,p,w,wp):
    # Same method and problem at H and H/2, normalized by exact h^(p+1).
    # Also compare slope differences for each distinct-family method pair.
    Y=logratio(y[0],y[1]);P=logratio(p[0],p[1])
    W=w[:,None,None]*wp[None,:,None]/2
    def stats(a,b,W):
        W=np.broadcast_to(W,a.shape);valid=np.isfinite(a);ok=valid&np.isfinite(b);den=float(np.sum(W*ok));tot=float(np.sum(W*valid))
        if not den:return {'R2':None,'coverage':0.,'rank':None,'rmse':None}
        aa=np.where(ok,a,0);er=np.where(ok,a-b,0)
        ss=float(np.sum(W*aa*aa));d=float(np.sum(W*er*er))
        sure=ok&(abs(a)>1e-10);rr=np.sum(W*sure)
        # Tied/zero predicted variation scores as half a correct direction.
        sign=np.where(abs(b)<=1e-10,0,np.sign(b))
        return {'R2':1-d/ss if ss else None,'coverage':den/tot if tot else None,
                'rank':float(np.sum(W*np.where(sure,(1+np.sign(a)*sign)/2,0))/rr)if rr else None,
                'rmse':math.sqrt(d/den),'baselineRMS':math.sqrt(ss/den),'count':int(ok.sum())}
    return {'individualStepResponse':stats(Y,P,W),'pairStepResponse':stats(Y[:,:,0]-Y[:,:,1],P[:,:,0]-P[:,:,1],2*W[:,:,0])}
def actual_negative(y,w,wp):
    u=logratio(y[0],y[1]);W=w[:,None,None]*wp[None,:,None]/2;ok=np.isfinite(u);den=np.sum(W*ok)
    return {key:float(np.sum(W*(ok&(u<-threshold)))/den)for key,threshold in [('negativeFraction',1e-10),('negativeAtLeast1pct',math.log(1.01)),('negativeAtLeast10pct',math.log(1.10))]}
def dominate(x,pairs):
    a,b=[normrows(z)for z in x];out=[]
    for i,j in pairs:
        s0=float(old.sign(np.array(a[i]),np.array(a[j])));s1=float(old.sign(np.array(b[i]),np.array(b[j])))
        if s0*s1<0 or (s0==0 and s1==0):out.append(np.nan)
        else:out.append(s0 if s0 else s1)
    return np.array(out)
def dominance_metric(y,x,w,wp):
    z=old.sign(y[:,:,0],y[:,:,1]);a=np.broadcast_to(x[None,:],z.shape);v=np.isfinite(z)&(z!=0);ok=v&np.isfinite(a);W=w[:,None]*wp[None,:]
    d=np.sum(W*ok);t=np.sum(W*v)
    return {'concordance':float(np.sum(W*np.where(ok,(1+a*z)/2,0))/d)if d else None,'coverage':float(d/t)if t else None}
def project(z,V,k):
    k=len(V) if k=='all'else min(k,len(V));v=V[:k]
    return z@v.T@v,k
def score_projected(x0,x1,ab,h):
    a,b=ab;v=a@x0.T+h*(b@x1.T);d=math.sqrt(len(a));u=np.linalg.norm(v,axis=0)/d
    sc=(np.linalg.norm(a,axis=0)@abs(x0.T)+h*np.linalg.norm(b,axis=0)@abs(x1.T))/d
    return np.where((sc>0)&(u<=1e-12*sc),np.nan,u)
def retention(x0,x1,z0,z1,sc,h):
    # Step-adjusted Frobenius coordinate metric. Normalize grade weights by
    # their maximum, so uniform units and very different rates are harmless.
    a,b=sc[0],h*sc[1];mx=max(a,b)
    if not mx:return np.full(len(x0),np.nan)
    a/=mx;b/=mx
    den=a*a*np.sum(x0*x0,axis=1)+b*b*np.sum(x1*x1,axis=1)
    er=a*a*np.sum((x0-z0)**2,axis=1)+b*b*np.sum((x1-z1)**2,axis=1)
    return np.divide(den-er,den,out=np.full_like(den,np.nan),where=den>0)
def family_cv(names,ii,pairs,x,L,hs,sc,mode,dynamic=False):
    # x0/x1 contain all methods at this order. For every test pair remove both
    # families, and for stage-specific comparisons also all equal-budget tables.
    # Projection retains known test coefficients; basis fits never use them.
    m=len(L[0]) if dynamic else len(L);n=len(pairs);d=x[0].shape[1]
    keys=[f'principal/{k}'for k in K]+[f'joint-unit/{k}'for k in K]+[f'joint-context/{k}'for k in K]+[f'grade-separated/{k}'for k in SEPK]
    P={k:np.full((2,m,n,2),np.nan)for k in keys};A={k:np.full((2,m,n,2),np.nan)for k in keys};counts={k:[]for k in keys};train=[]
    for pi,(i,j)in enumerate(pairs):
        i,j=ii[i],ii[j];a0,b0=params(names[i]);a1,b1=params(names[j]);tested={a0,a1};stages={b0,b1}
        allow=[k for k,n0 in enumerate(names)if params(n0)[0]not in tested and
               (mode!='published'or INV[n0]['group']=='published') and (mode!='stage'or params(n0)[1]not in stages)]
        train.append(len(allow))
        if not allow:continue
        nn=[names[k]for k in allow];tr0=x[0][allow];tr1=x[1][allow];y0=x[0][[i,j]];y1=x[1][[i,j]]
        z=np.c_[y0,y1]
        v0,_=prof.spectrum(tr0,nn);v1,_=prof.spectrum(tr1,nn);vu,_=prof.spectrum(np.c_[tr0,tr1],nn)
        constant={}
        for k in K:
            q0,n0=project(y0,v0,k);constant[f'principal/{k}']=(q0,np.zeros_like(y1),n0)
            q,n0=project(z,vu,k);constant[f'joint-unit/{k}']=(q[:,:d],q[:,d:],n0)
        for k in SEPK:
            kk='all'if k=='all'else k//2;q0,n0=project(y0,v0,kk);q1,n1=project(y1,v1,kk)
            constant[f'grade-separated/{k}']=(q0,q1,n0+n1)
        for kind,(_,_,nd)in constant.items():counts[kind].append(nd)
        for c in range(m):
            for r in range(2):
                h=hs[r,c];ab=L[r][c]if dynamic else L[c];ss=sc[r,c]if dynamic else sc[c]
                for kind,(q0,q1,nd)in constant.items():
                    P[kind][r,c,pi]=score_projected(q0,q1,ab,h)
                    A[kind][r,c,pi]=retention(y0,y1,q0,q1,ss,h)
                # Contextual SVD uses the field's grade scale, not measured
                # test errors or test-family profiles to construct the basis.
                s0,s1=ss;a,b=s0,h*s1;mx=max(a,b)
                if not mx:continue
                a/=mx;b/=mx
                vc,_=prof.spectrum(np.c_[a*tr0,b*tr1],nn)
                tgt=np.c_[a*y0,b*y1]
                for k in K:
                    q,nd=project(tgt,vc,k);counts[f'joint-context/{k}'].append(nd)
                    q0=q[:,:d]/a if a else np.zeros_like(y0);q1=q[:,d:]/b if b else np.zeros_like(y1)
                    kind=f'joint-context/{k}'
                    P[kind][r,c,pi]=score_projected(q0,q1,ab,h)
                    A[kind][r,c,pi]=retention(y0,y1,q0,q1,ss,h)
    return P,A,{k:[min(v),max(v)]if v else None for k,v in counts.items()},[min(train),max(train)]
def report_panel(p,names,ii,pairs,R,E,scale,L,actual,hs,models,mode='all'):
    shape=actual[:, :, ii].shape;N=[names[i]for i in ii]
    y=to_pair(actual[:,:,ii],pairs,shape)
    wp=old.bw([old.pair_key(names[ii[i]],names[ii[j]])for i,j in pairs]);w=old.bw([old.case_key(z)for z in models])
    # Full relative elementary-differential map; mathematically equivalent
    # conventional map and coefficient conversion (checked below).
    LC=[(a*scale[0],b*scale[1])for a,b in L]
    scales={'relative':np.array([[np.linalg.norm(a)/math.sqrt(len(a)),np.linalg.norm(b)/math.sqrt(len(b))]for a,b in L]),
            'conventional':np.array([[np.linalg.norm(a)/math.sqrt(len(a)),np.linalg.norm(b)/math.sqrt(len(b))]for a,b in LC])}
    pred={};prR=[z[ii]for z in R];prE=[z[ii]for z in E]
    orac,cos,cancel=magnitudes(prR,L,hs)
    test,_,_=magnitudes(prE,LC,hs)
    for k,v in orac.items():assert np.allclose(v,test[k],rtol=5e-10,atol=1e-300,equal_nan=True),(p,k)
    for k,v in orac.items():pred[k]=to_pair(v,pairs,shape)
    dom={};energy={};dims={};training={};intrinsic={}
    for label,x,obs in [('relative',R,L),('conventional',E,LC)]:
        sel=[z[ii]for z in x];sc=scales[label]
        for k,v in scalar_context(sel,sc,hs).items():pred[label+'/'+k]=to_pair(v,pairs,shape)
        d0=dominate(sel,pairs);dom[label]={str(div):dominance_metric(y[im],d0,w,wp)for im,div in enumerate(MESH)}
        if mode!='synthetic':
            P,A,dd,tt=family_cv(names,ii,pairs,x,obs,hs,sc,mode)
            for k,v in P.items():pred[label+'/'+k]=v
            for k,v in A.items():
                W=w[:,None,None]*wp[None,:,None]/2
                z=v[1];ok=np.isfinite(z);energy[label+'/'+k]={'fineProfileSkill':float(np.sum(W*np.where(ok,z,0))/np.sum(W*ok))if np.any(ok)else None,
                                   'minimum':float(np.nanmin(z))if np.any(ok)else None}
            dims[label]=dd;training[label]=tt
        # Parameter-free grade ratio theta (dimensionless if both grade maps nonzero).
        theta=np.divide(hs[1]*sc[:,1],sc[:,0],out=np.full(len(sc),np.nan),where=sc[:,0]>0)
        intrinsic[label]={'thetaH2Summary':old.kvmeans(theta,models),'thetaH2Median':float(np.nanmedian(theta)) if np.any(np.isfinite(theta))else None,
                          'zeroGrade0':int(np.sum(sc[:,0]==0)),'zeroGrade1':int(np.sum(sc[:,1]==0))}
    pred['relative-max']=to_pair(np.max(abs(prR[0]),axis=1),pairs,shape)
    pred['conventional-max']=to_pair(np.max(abs(prE[0]),axis=1),pairs,shape)
    # Unit/rescaling invariant analytic identity for norm context:
    # s_n' = a b^−n s_n, s_{n+1}' = a b^−(n+1)s_{n+1}, h'=b h.
    # Pure contextual grade norm ratios are unchanged; replay nontrivial rational units.
    for label,sc in scales.items():
        s=sc*np.array([3*7**-(p+1),3*7**-(p+2)],float)
        q0=np.divide(hs[1]*sc[:,1],sc[:,0],out=np.zeros(len(sc)),where=sc[:,0]!=0)
        q1=np.divide(7*hs[1]*s[:,1],s[:,0],out=np.zeros(len(sc)),where=s[:,0]!=0)
        assert np.allclose(q0,q1,rtol=1e-12,atol=1e-300)
    summary={};groups={'all':list(range(len(models)))}
    groups.update({s:[k for k,z in enumerate(models)if z['study']==s]for s in sorted({z['study']for z in models})})
    for k,jj in groups.items():
        W=old.bw([old.case_key(models[j])for j in jj]);a=summary.setdefault(k,{})
        a['negativeStepResponse']=actual_negative(y[:,jj],W,wp)
        a['predictors']={}
        for label,v in pred.items():
            z={str(div):old.metrics(y[im,jj],v[im,jj],W,wp)for im,div in enumerate(MESH)};z.update(slopes(y[:,jj],v[:,jj],W,wp));a['predictors'][label]=z
    # All response statistics outside norms use the independent same-model steps.
    # No p7/p8 literature-only reconstruction is claimed when fewer than one
    # other training family remains.
    sens={}
    main=('relative/principal','relative/context-two-L2','conventional/principal','conventional/context-two-L2','grade-magnitude-RMS','signed-two-grade',
          'relative/joint-unit/3','relative/joint-context/3','conventional/joint-unit/3','conventional/joint-context/3')
    for k in main:
        if k not in pred:continue
        v=pred[k];r=[]
        for domain in {old.dom(z)for z in models}:
            jj=[i for i,z in enumerate(models)if old.dom(z)!=domain];W=old.bw([old.case_key(models[j])for j in jj]);r.append(old.metrics(y[1,jj],v[1,jj],W,wp)['logR2'])
        r=[z for z in r if z is not None];sens[k]=[min(r),max(r)]if r else None
    # The contextual triangle magnitude bounds the *two-grade truncated vector*;
    # it is not an a priori bound on the full unknown remainder.
    for label in ('relative','conventional'):
        u=pred[label+'/context-two-L1'];q=pred['signed-two-grade'];assert np.all(q[np.isfinite(q)]<=u[np.isfinite(q)]*(1+2e-12))
    # Compare source geometry without adding artificial independent method data.
    out={'methods':N,'pairs':len(pairs),'pairFamilies':len(set(old.pair_key(N[i],N[j])for i,j in pairs)),'studies':summary,
         'profileRetention':energy,'basisDimensionRanges':dims,'trainMethodRanges':training,'dominance':dom,'theta':intrinsic,
         'leaveDomainFineLogR2Range':sens,'sameCaseGradeCosine':{'mean':float(np.nanmean(cos)),'negativeFraction':float(np.mean(cos[np.isfinite(cos)]<0)) if np.any(np.isfinite(cos)) else None},
         'unresolvedSignedCells':int(np.isnan(orac['signed-two-grade']).sum())}
    return out
def rankblock(exact,R,E,names,ii):
    Z=[exact[0][i]+exact[1][i]for i in ii]
    Y=[exact[0][i]for i in ii];C=lambda a:[[v-z for v,z in zip(q,a[0])]for q in a[1:]]
    out={'principalRank':prof.exactrank(Y)[0],'principalCentered':prof.exactrank(C(Y))[0],
         'jointRank':prof.exactrank(Z)[0],'jointCentered':prof.exactrank(C(Z))[0]}
    for label,v in [('relative',R),('conventional',E)]:
        T=np.c_[v[0][ii],v[1][ii]];_,s=prof.spectrum(T,[names[j]for j in ii]);out[label]=s
    return out
def run(p,D,T10,models):
    names=METHODS[p];tabs=[INV[n]['tab']for n in names];exact,R,E,scale=residuals(tabs,p);L=maps(D,T10,models,p)
    hs=np.array([[float(G.mpq(z['h'])/div)for z in models]for div in MESH])
    actual=np.array([[[float(z['actual'][str(div)][m][0])/(float(G.mpq(z['h'])/div)**(p+1))if not z['actual'][str(div)][m][1]else np.nan for m in names]for z in models]for div in MESH])
    out={'treeCounts':[len(v[0])for v in exact],'panels':{},'ranks':{}}
    fixed=read(PREV/'profile-ranks.json')[str(p)]['fixedStabilityPolynomials']
    groups=[('all',list(range(len(names))),'all'),('published',[i for i,m in enumerate(names)if INV[m]['group']=='published'],'published')]
    # Same-stage controls where multiple independent families exist, not any new solves.
    for s in sorted({params(m)[1]for m in names}):groups.append(('stages-'+str(s),[i for i,m in enumerate(names)if params(m)[1]==s],'stage'))
    for j,z in enumerate(fixed):groups.append(('fixed-R-'+str(j+1),[names.index(m)for m in z['methods']],'all'))
    for label,ii,mode in groups:
        pairs=[(i,j)for i,j in combinations(range(len(ii)),2)if params(names[ii[i]])[0]!=params(names[ii[j]])[0]]
        if not pairs:continue
        out['ranks'][label]=rankblock(exact,R,E,names,ii)
        z=report_panel(p,names,ii,pairs,R,E,scale,L,actual,hs,models,mode);out['panels'][label]=z
        a=z['studies']['all'];b=a['predictors'];print(p,label,'rank',out['ranks'][label]['jointRank'],out['ranks'][label]['jointCentered'],'negative step response',a['negativeStepResponse'],flush=True)
        for k in ('relative/principal','conventional/principal','relative/unit-two-grade','relative/context-two-L2','conventional/context-two-L2','grade-magnitude-RMS','signed-two-grade','relative/principal/3','relative/joint-unit/3','relative/joint-context/3','relative/grade-separated/4'):
            rec=b[k];print(' ',k,'fine',rec['2']['logR2'],'pairStep',rec['pairStepResponse']['R2'],'individualStep',rec['individualStepResponse']['R2'],flush=True)
    return out
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--orders',nargs='+',type=int,default=list(ORDERS));pa.add_argument('--output',type=Path,default=HERE/'study.json.gz');args=pa.parse_args()
    D=read(PREV/'holdout-jets.json.gz');T10=read(HERE/'grade10.json.gz')if 8 in args.orders else None
    models=[z for z in D['holdout']if z['actual']is not None];assert len(models)==45
    out={}
    for p in args.orders:
        out[str(p)]=run(p,D,T10,models)
        with gzip.GzipFile(args.output,'wb',mtime=0)as f:f.write(json.dumps(out,separators=(',',':'),sort_keys=True,allow_nan=False).encode())
