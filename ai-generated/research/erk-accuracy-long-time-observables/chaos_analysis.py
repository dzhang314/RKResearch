#!/usr/bin/env python3
"""Whole-seed observable uncertainty and signed quadratic-balance transfer."""
from prepare import BASE,Q
from collections import defaultdict,Counter
from itertools import combinations
import json,gzip,math,statistics
import numpy as np
D=json.loads((BASE/'design.json').read_text());M=json.loads((BASE/'methods.json').read_text());B=json.loads((BASE/'balance.json').read_text())
I={a['index']:n for n,a in M.items()};OBS=('x','y','z','x2','y2','z2','xy')
S={r['code']:r for r in D['chaotic']}
def read(p):return json.load(gzip.open(p,'rt'))
def rms(x):return float(np.sqrt(np.mean(np.asarray(x)**2)))
def stat(z):
    z=list(z);return dict(count=len(z),median=statistics.median(z)if z else None,min=min(z)if z else None,max=max(z)if z else None)
def v(x):return list(map(float,x))
def se(x):return x.std(axis=0,ddof=1)/math.sqrt(len(x))
def nzdivide(a,b):
    return np.divide(a,b,out=np.full_like(a,np.nan),where=b>0)
def obs_summary(X,Y):
    # Separate fixed initial-state seeds are the independent replicates, not
    # the 8 correlated time blocks in each trajectory.
    a=X.mean(axis=1);b=Y.mean(axis=1);d=a-b;mu=a.mean(axis=0);rm=b.mean(axis=0);sd=se(d);z=nzdivide(d.mean(axis=0),sd)
    scale=se(b);drift=nzdivide(d.mean(axis=0),scale)
    return dict(mean=v(mu),referenceMean=v(rm),standardError=v(se(a)),referenceStandardError=v(scale),
                pairedMeanDifference=v(d.mean(axis=0)),pairedStandardError=v(sd),pairedStandardized=v(z),
                absoluteExceed2=int(np.sum(abs(z)>2)),referenceScaledDistance=rms(drift),maximumPairedStandardized=float(np.max(abs(z))))
def blocks():
    z={}
    for key,rows in read(BASE/'chaotic.json.gz').items():
        _,m,h,ref=key.split('-');m=int(m);ref=int(ref);h=h.replace('_','/')
        q=defaultdict(lambda:np.full((8,8,13),np.nan))
        for r in rows:
            assert r[0]=='C'
            code,j,seed,block=map(int,r[1:5]);assert code==m
            n=I[j]if j>=0 else f'ref{ref}'
            q[n][seed,block-1]=list(map(float,r[5:]))
        assert all(np.all(np.isfinite(a))for a in q.values())
        z[m,h,ref]=dict(q)
    return z
def direction(a,b):
    n=np.linalg.norm(a)*np.linalg.norm(b)
    return float(np.dot(a,b)/n)if n else None
def run():
    X=blocks();out={};allrows=[]
    for model,sp in S.items():
        r0=X[model,sp['referenceHs'][0],1]['ref1'];r1=X[model,sp['referenceHs'][1],2]['ref2']
        obs0,obs1=r0[:,:,:7],r1[:,:,:7];ref=obs1.mean(axis=(0,1));scale=ref[3:6];refstat=obs_summary(obs0,obs1)
        q=dict(referenceComparison=refstat,refineHalves={},tables={})
        for key,refx in [('ref1',obs0),('ref2',obs1)]:
            # Same seed, compare earlier/later blocks at equal sample duration.
            q['refineHalves'][key]=obs_summary(refx[:,:4],refx[:,4:])
        for hh in sp['hs']:
            h=float(Q(hh));tab=X[model,hh,0];q['tables'][hh]={}
            for name,A in tab.items():
                p=M[name]['order'];c=obs_summary(A[:,:,:7],obs1);Y=A[:,:,7:10];Z=A[:,:,10:13]
                mean=Y.mean(axis=(0,1));tel=Z.mean(axis=(0,1));mag=rms(mean/scale)
                rec=dict(mean=v(mean),telescoping=v(tel),absoluteClosure=float(np.max(abs(Y-Z))),
                         relativeClosure=rms((mean-tel)/scale)/mag,scale=v(scale),magnitude=mag,
                         seedStandardError=v(se(Y.mean(axis=1))),predictions={})
                for i in (1,2):
                    b=B['referenceMoments'][str(model)][str(i)][name]
                    a=np.array(b['leading'])*h**p;raw=a+np.array(b['rawNext'])*h**(p+1);mod=a+np.array(b['modifiedNext'])*h**(p+1)
                    r={}
                    for nm,v0 in [('leading',a),('twoRaw',raw),('twoModified',mod)]:
                        r[nm]=dict(vector=v(v0),magnitude=rms(v0/scale),relativeVectorError=rms((v0-mean)/scale)/mag,
                                   signedCosine=direction(v0/scale,mean/scale))
                    rec['predictions'][str(i)]=r
                q['tables'][hh][name]=dict(observables=c,balance=rec)
                allrows.append(dict(model=model,h=hh,method=name,order=p,
                   obsDistance=c['referenceScaledDistance'],pairedMax=c['maximumPairedStandardized'],count2=c['absoluteExceed2'],
                   balance=mag,relativeClosure=rec['relativeClosure'],
                   raw=rec['predictions']['2']['twoRaw']['magnitude'],mod=rec['predictions']['2']['twoModified']['magnitude'],
                   lead=rec['predictions']['2']['leading']['magnitude'],
                   rawError=rec['predictions']['2']['twoRaw']['relativeVectorError'],
                   modError=rec['predictions']['2']['twoModified']['relativeVectorError'],
                   leadError=rec['predictions']['2']['leading']['relativeVectorError'],
                   refDifference=abs(rec['predictions']['1']['twoModified']['magnitude']-rec['predictions']['2']['twoModified']['magnitude'])/max(rec['predictions']['2']['twoModified']['magnitude'],1e-300)))
        out[sp['id']]=q
    return out,allrows
def sg(a,b):
    return 0 if abs(a-b)<=1e-10*max(abs(a),abs(b),1e-300)else(1 if a>b else -1)
def score(a,channel,pred,order):
    d=defaultdict(dict)
    for x in a:
        if x['order']==order:d[x['model'],x['h']][x['method']]=x
    W=WR=R=SS=EE=WT=0.;npair=0
    cnt=Counter(k[0]for k in d)
    for k,z in d.items():
        prs=[(a,b)for a,b in combinations(sorted(z),2)if M[a]['family']!=M[b]['family']]
        if not prs:continue
        fam=Counter(tuple(sorted((M[a]['family'],M[b]['family'])))for a,b in prs)
        for a,b in prs:
            x,y=z[a][channel],z[b][channel]
            if pred=='quadraticPairL2':u,v=B['quadraticPairL2'][a],B['quadraticPairL2'][b]
            elif pred in M[a]:u,v=M[a][pred],M[b][pred]
            else:u,v=z[a][pred],z[b][pred]
            w=1/(len(cnt)*cnt[k[0]]*len(fam)*fam[tuple(sorted((M[a]['family'],M[b]['family'])))])
            aa,bb=sg(x,y),sg(u,v);WT+=w;npair+=1
            if aa:WR+=w;R+=w*(1+aa*bb)/2
            if min(x,y,u,v)>0:
                t=math.log(x/y);f=math.log(u/v);SS+=w*t*t;EE+=w*(t-f)**2;W+=w
    return dict(rank=R/WR if WR else None,logR2=1-EE/SS if SS else None,logCoverage=W/WT if WT else None,pairs=npair)
def main():
    O,A=run();R={}
    for code,sp in S.items():
        a=[x for x in A if x['model']==code];q={}
        for hh in sp['hs']:
            z=[r for r in a if r['h']==hh];q[hh]=dict(standardizedObservedMeans=stat(x['obsDistance']for x in z),
                    pairedExceed2=sum(x['count2']for x in z),tests=7*len(z),balance=stat(r['balance']for r in z),
                    relativeClosure=stat(r['relativeClosure']for r in z),leadingVectorError=stat(r['leadError']for r in z),
                    twoRawVectorError=stat(r['rawError']for r in z),twoModifiedVectorError=stat(r['modError']for r in z),
                    referenceMomentChange=stat(r['refDifference']for r in z))
        R[sp['id']]=q
    comp={}
    for p in (4,5,6,7,8):
        comp[str(p)]={k:{n:score(A,k,n,p)for n in
           (['relativeMax','conventionalL2']if k=='obsDistance'else['relativeMax','conventionalL2','quadraticPairL2','lead','raw','mod'])}
                 for k in ('obsDistance','balance')}
    result=dict(models=O,summary=R,scores=comp,observations=list(A))
    (BASE/'chaos-summary.json').write_text(json.dumps(result,sort_keys=True,indent=1,allow_nan=False)+'\n')
    for k,z in O.items():print(k,'reference paired std',z['referenceComparison']['pairedStandardized'],'ref dist',z['referenceComparison']['referenceScaledDistance'])
    for k,z in R.items():
        for h,r in z.items():print(k,h,'dist median',r['standardizedObservedMeans']['median'],'>2',r['pairedExceed2'],'/',r['tests'],'balance vec errors',r['leadingVectorError']['median'],r['twoModifiedVectorError']['median'])
    for p,v0 in comp.items():print(p,{k:{n:(r['rank'],r['logR2'])for n,r in v.items()}for k,v in v0.items()})
if __name__=='__main__':main()
