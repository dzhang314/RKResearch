#!/usr/bin/env python3
"""No-fit exact quantization score validation on archived point-level coefficient/RNE errors."""
from pathlib import Path
import os,sys,json,gzip,math,argparse
from itertools import combinations
from collections import Counter
import numpy as np
import gmpy2 as G
HERE=Path(__file__).resolve().parent
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(HERE.parent/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
import transfer as old
from collect import INV,METHODS,ORDERS,read,trees,fac,sym
Q=G.mpq;BITS=(11,24,53);MESH=(1,2)
def logarr(a):
    z=np.full_like(a,np.nan);np.log(a,out=z,where=(a>0)&np.isfinite(a));return z
def wtquant(a,w,qs=(.1,.5,.9)):
    w=np.broadcast_to(w,a.shape).ravel();a=np.asarray(a).ravel();ok=np.isfinite(a)&(w>0);v=a[ok];w=w[ok]
    if not len(v):return None
    ii=np.argsort(v);v=v[ii];w=w[ii];x=(w.cumsum()-w/2)/w.sum();return list(map(float,np.interp(qs,x,v)))
def weighted_cases(models):return old.bw([old.case_key(z)for z in models])
def pairweights(names,pairs):return old.bw([old.pair_key(names[i],names[j])for i,j in pairs])
def methodweights(names):return old.bw([(INV[m]['family'],)for m in names])
def pairs_for(names):return [(i,j)for i,j in combinations(range(len(names)),2)if INV[names[i]]['family']!=INV[names[j]]['family']]
def flatpair(x,pairs):
    a=x.reshape((-1,x.shape[-1]))
    return old.target_pair(a,pairs)
def grade_data(D,names):
    n=len(names);out={}
    for q in BITS:
        X=[];C=[];C2=[];g=[];mag=[];Qn=[]
        for name in names:
            v=D['methods'][name]['sweep'][str(q)];r=v['grades'];u=Q(1,1<<q)
            a=[[Q(z['normalized'])for z in r[str(k)]]for k in range(1,6)]
            b=[[Q(z['coefficients'][0])for z in r[str(k)]]for k in range(1,6)]
            c=[[Q(z['coefficients'][0])+(u*Q(z['coefficients'][1])if len(z['coefficients'])>1 else 0)for z in r[str(k)]]for k in range(1,6)]
            gg=next(k for k,x in enumerate(a,1)if any(x));assert gg==v['g']
            X.append(a);C.append(b);C2.append(c);g.append(gg);mag.append(float(max(abs(x)for x in a[gg-1])))
            Qn.append([float(max(map(abs,x)))for x in a])
        cast=lambda V:[np.array([[float(w)for w in z[k]]for z in V])for k in range(5)]
        out[q]={'exact':cast(X),'linear':cast(C),'quadratic':cast(C2),'g':np.array(g),'mag':np.array(mag),'maxpergrade':np.array(Qn)}
    return out
def mag_signed(L,A,h,fscale,K):
    V=0;M=0
    for i in range(K):
        V=V+h**i*(L[i]@A[i].T)
        M=M+h**i*(np.linalg.norm(L[i],axis=0)@abs(A[i].T))
    v=np.linalg.norm(V,axis=0);x=np.where((M>0)&(v<=1e-12*M),np.nan,v/(math.sqrt(len(L[0]))*fscale))
    return x
def phase_score(D,names,L,h,fscale,model,K):
    # Linearized signed phase vector ordered (leaf, chain2, chain3, bush3).
    c=next(i for i,t in enumerate(trees(3))if fac(t)==6);b=1-c
    U=np.column_stack((L[0][:,0],h*L[1][:,0],h*h*L[2][:,c],h*h*L[2][:,b]))
    U=U[:,:K]/(math.sqrt(len(U))*fscale);Gm=U.T@U;out=[]
    for m in names:
        A=D['methods'][m]['phaseGram'][model];A=[r[:K]for r in A[:K]]
        if any(z is None for r in A for z in r):out.append(np.nan);continue
        z=np.array([[float(Q(x))for x in r]for r in A]);u=float(np.sum(z*Gm));s=float(np.sum(abs(z*Gm)))
        assert u>=-1e-12*max(s,1e-300)
        out.append(math.sqrt(max(0,u)))
    return np.array(out)
def arrays(D,C,names):
    ds=grade_data(D,names);models=C['models'];M=len(names);shape=(len(models),len(BITS),len(MESH),M)
    Y={k:np.empty(shape)for k in ('coefficient','arithmetic','initial')}
    pred={}
    def add(k,ci,qi,hi,v):
        if k not in pred:pred[k]=np.full(shape,np.nan)
        pred[k][ci,qi,hi]=v
    maxcond=0
    for ci,sp in enumerate(models):
        src=C['data'][sp['id']];f0=src['fscale'];L=[np.array(src['conventionalMaps'][str(k)])for k in range(1,6)]
        normL=np.array([np.linalg.norm(x)/math.sqrt(len(x))/f0 for x in L])
        for qi,q in enumerate(BITS):
            d=ds[q];u=2.**-q
            for hi,div in enumerate(MESH):
                h=float(Q(sp['h'])/div);raw=src['actual'][str(q)][str(div)]
                for j,m in enumerate(names):
                    r=raw[m];assert not r[-1]
                    for k,x in [('coefficient',r[1]),('initial',r[2]),('arithmetic',r[3])]:
                        Y[k][ci,qi,hi,j]=x/(u*h*f0)
                for k in range(1,4):add('format-Q'+str(k),ci,qi,hi,d['maxpergrade'][:,k-1])
                add('format-max123',ci,qi,hi,np.max(d['maxpergrade'][:,:3],axis=1))
                add('format-leading-magnitude',ci,qi,hi,d['mag'])
                for K in (1,2,3,5):
                    for name in ('exact','linear','quadratic'):
                        v=mag_signed(L,d[name],h,f0,K)
                        add(f'signed-{name}-through{K}',ci,qi,hi,v)
                    mag=np.stack([np.linalg.norm(a,axis=1)*(h**i)*normL[i]for i,a in enumerate(d['exact'][:K])])
                    add(f'context-grade-RMS-through{K}',ci,qi,hi,np.sqrt(np.sum(mag*mag,axis=0)))
                    add(f'context-grade-triangle-through{K}',ci,qi,hi,mag.sum(axis=0))
                lead=np.array([mag_signed(L,[a[j:j+1]if i+1==g else np.zeros_like(a[j:j+1])for i,a in enumerate(d['exact'])],h,f0,5)[0]for j,g in enumerate(d['g'])])
                add('context-leading-grade',ci,qi,hi,lead)
                for model in ('correlated','independentMarginals','independentBinadeUniform'):
                    for K in (1,2,4):
                        v=phase_score(D,names,L,h,f0,model,K)
                        # Eventual phase formulas require the exact start
                        # threshold; don't silently apply them before it.
                        v=np.where([q>=D['methods'][m]['start']for m in names],v,np.nan)
                        add(f'phase-{model}-{K}',ci,qi,hi,v)
    return Y,pred,ds
def leading_score(Y,grades,mags,models,names,pairs,caseW,wp):
    # Y shape cases,q,mesh,method. For equal leakage grades no physical step
    # scale is needed to compare magnitudes. Grade changes predict ranking only.
    y=flatpair(Y,pairs);W=np.repeat(caseW,len(BITS)*len(MESH))/len(BITS)/len(MESH)
    g=np.array([[grades[q][i]for i,j in pairs]for q in BITS]);h=np.array([[grades[q][j]for i,j in pairs]for q in BITS])
    a=np.array([[mags[q][i]for i,j in pairs]for q in BITS]);b=np.array([[mags[q][j]for i,j in pairs]for q in BITS])
    z=np.where(g<h,1,np.where(g>h,-1,old.sign(a,b)))
    z=np.broadcast_to(z[None,:,None,:],(len(models),len(BITS),len(MESH),len(pairs))).reshape(len(y),len(pairs))
    x=old.sign(y[:,:,0],y[:,:,1]);ok=np.isfinite(x)&(x!=0)&np.isfinite(z);w=W[:,None]*wp[None,:]
    rr=float(np.sum(w*np.where(ok,(1+x*z)/2,0))/np.sum(w*ok))if ok.any()else None
    pa=np.where(g==h,a,np.nan);pb=np.where(g==h,b,np.nan)
    v=np.stack((pa,pb),axis=-1)
    v=np.broadcast_to(v[None,:,None,:,:],(len(models),len(BITS),len(MESH),len(pairs),2)).reshape(y.shape)
    o=old.metrics(y,v,W,wp);return dict(o,gradeThenSizeConcordance=rr)
def absolute_calib(E,P,models,names):
    w=weighted_cases(models)[:,None,None,None]*methodweights(names)[None,None,None,:]/len(BITS)/len(MESH)
    u=np.full_like(E,np.nan);np.divide(E,P,out=u,where=(P>0)&(E>0)&np.isfinite(P)&np.isfinite(E))
    return {'actualOverPredictionQuantiles':wtquant(u,w),'positiveCoverage':float(np.sum(np.broadcast_to(w,u.shape)*np.isfinite(u)))}
def report_group(Y,P,D,models,names,ds):
    pairs=pairs_for(names)
    if not pairs:return None
    w=weighted_cases(models);wp=pairweights(names,pairs);allW=np.repeat(w,len(BITS)*len(MESH))/len(BITS)/len(MESH)
    target=flatpair(Y['coefficient'],pairs);pr={}
    for k,v in P.items():
        a=flatpair(v,pairs)
        pr[k]=dict(old.metrics(target,a,allW,wp),absolute=absolute_calib(Y['coefficient'],v,models,names))
    hier=leading_score(Y['coefficient'],{q:ds[q]['g']for q in BITS},{q:ds[q]['mag']for q in BITS},models,names,pairs,w,wp)
    # Pure arithmetic is a separate target; no addition of scalar error magnitudes.
    ari=flatpair(Y['arithmetic'],pairs);cross={}
    for k in ('format-Q1','format-leading-magnitude','signed-exact-through5','phase-correlated-4','phase-independentBinadeUniform-4'):
        cross[k]=old.metrics(ari,flatpair(P[k],pairs),allW,wp)
    cross['actual-coefficient-as-predictor']=old.metrics(ari,target,allW,wp)
    # Phase-average score uses both q24 and q53, beyond all format thresholds.
    # These are two fixed formats, not a complete uniform phase sample.
    assert max(D['methods'][m]['start']for m in names)<=24
    E=np.sqrt(np.mean(Y['coefficient'][:,1:,:,:]**2,axis=1));z=E.reshape((-1,len(names)));w0=np.repeat(w,len(MESH))/len(MESH);res={}
    for k in ('phase-correlated-1','phase-correlated-2','phase-correlated-4','phase-independentMarginals-4','phase-independentBinadeUniform-4','signed-exact-through5'):
        V=np.sqrt(np.mean(P[k][:,1:,:,:]**2,axis=1));a=V.reshape(z.shape)
        o=old.metrics(old.target_pair(z,pairs),old.target_pair(a,pairs),w0,wp)
        ratio=np.divide(E,V,out=np.full_like(E,np.nan),where=(V>0)&np.isfinite(V)&(E>0))
        o['actualOverPredictionQuantiles']=wtquant(ratio,w[:,None,None]*methodweights(names)[None,None,:]/len(MESH))
        res[k]=o
    r=np.divide(Y['coefficient'],Y['arithmetic'],out=np.full_like(Y['coefficient'],np.nan),where=(Y['arithmetic']>0))
    W=w[:,None,None,None]*methodweights(names)[None,None,None,:]/len(BITS)/len(MESH)
    ratios={'all':wtquant(r,W)}
    for j,q in enumerate(BITS):ratios[str(q)]=wtquant(r[:,j],W[:,0]*len(BITS))
    return {'methods':names,'familyPairs':len(set(old.pair_key(names[i],names[j])for i,j in pairs)),'models':len(models),
            'coefficient':pr,'leadingHierarchy':hier,'arithmeticCross':cross,'phaseTwoFormatRMS':res,'coefficientOverArithmetic':ratios}
def moments_sweep(D):
    start=max(v['start']for v in D['methods'].values());out={}
    for m,z in D['methods'].items():
        sweep=z['sweep'];ss=[v for q,v in sweep.items()if int(q)>=start]
        q={}
        for a,k in [('g1','Q1'),('g2','Q2Linear')]:
            xs=[Q(x[k])for x in ss];mu=sum(xs)/len(xs);s2=sum(v*v for v in xs)/len(xs);t=z['phaseMoments'][a]
            if t['available']:
                e=Q(t['second'])
                q[a]={'sampleMean':str(mu),'sampleSecond':str(s2),'fullPhaseMean':t['mean'],'fullPhaseSecond':t['second'],'sampleOverFullSecond':float(s2/e)if e else None}
        out[m]=q
    return {'commonStart':start,'formats':114-start,'methods':out}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=HERE/'coefficient-validation.json.gz');a=p.parse_args()
    D=read(HERE/'quantization.json.gz');C=read(HERE/'low-grade.json.gz');out={'phaseSweepCalibration':moments_sweep(D),'orders':{}}
    for p in ORDERS:
        names=METHODS[p];Y,P,ds=arrays(D,C,names);models=C['models'];o={}
        for label,ii in [('all',list(range(len(names)))),('published',[i for i,m in enumerate(names)if INV[m]['group']=='published'])]:
            N=[names[i]for i in ii]
            if not pairs_for(N):continue
            sd={q:dict(ds[q],g=ds[q]['g'][ii],mag=ds[q]['mag'][ii])for q in BITS}
            Y0={k:v[...,ii]for k,v in Y.items()};P0={k:v[...,ii]for k,v in P.items()}
            group=report_group(Y0,P0,D,models,N,sd);o[label]={'all':group,'sources':{}}
            for src in sorted({z['study']for z in models}):
                jj=[i for i,z in enumerate(models)if z['study']==src]
                o[label]['sources'][src]=report_group({k:v[jj]for k,v in Y0.items()},{k:v[jj]for k,v in P0.items()},D,[models[i]for i in jj],N,sd)
            print('p',p,label,'leading',group['leadingHierarchy']['gradeThenSizeConcordance'],'same-grade R2',group['leadingHierarchy']['logR2'],group['leadingHierarchy']['logCoverage'],flush=True)
            for k in ('format-Q1','signed-exact-through2','signed-exact-through3','signed-exact-through5','signed-linear-through5','signed-quadratic-through5','phase-correlated-4','phase-independentMarginals-4','phase-independentBinadeUniform-4'):
                v=group['coefficient'][k];print(k,v['rank'],v['logR2'],v['logCoverage'],v['absolute']['actualOverPredictionQuantiles'],flush=True)
            print('phase RMS calibration',[(k,v['logR2'],v['actualOverPredictionQuantiles'])for k,v in group['phaseTwoFormatRMS'].items()],flush=True)
            print('coefficient-vs-arithmetic',group['arithmeticCross']['actual-coefficient-as-predictor']['rank'],group['coefficientOverArithmetic'],flush=True)
        out['orders'][str(p)]=o
    with gzip.GzipFile(a.output,'wb',mtime=0)as f:f.write(json.dumps(out,separators=(',',':'),allow_nan=False,sort_keys=True).encode())
