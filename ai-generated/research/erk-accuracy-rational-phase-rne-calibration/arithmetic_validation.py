#!/usr/bin/env python3
"""RNE arithmetic-only ensemble calibration, separate from coefficient storage.
All state-distribution and field-scale observations are archived inputs."""
from pathlib import Path
import os,sys,json,gzip,math,argparse
from collections import defaultdict,Counter
from itertools import combinations
import numpy as np
import gmpy2 as G
HERE=Path(__file__).resolve().parent
F=Path(os.environ.get('RK_FACTOR',str(HERE.parent))).resolve()
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(F/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
import transfer as old
from collect import INV,METHODS,ORDERS,read,TH
from phase import roundT
from coefficient_validation import wtquant,logarr,pairs_for,pairweights,methodweights
Q=G.mpq;BITS=(11,24,53);MESH=('base','tenth')
ALIASES={'noncommuting-matrix-square-root','kaldor-investment-capital'}
def power(a):
    u,v=abs(int(a.numerator)),int(a.denominator)
    return bool(u and u&(u-1)==0 and v&(v-1)==0)
def small_energy(T,grouped):
    A,b=T;s=len(b)
    # Recursive direct-Butcher tape equality. Same ordered coefficient/prior
    # stage-class sequence => identical floating operations and stage arguments.
    sig=[];classes={};cls=[];grp=defaultdict(list)
    for i,row in enumerate(A):
        a=tuple((Q(v),cls[j])for j,v in enumerate(row)if v)
        g=classes.setdefault(a,len(classes));sig.append(a);cls.append(g);grp[g].append(i)
    if not grouped:grp={i:[i]for i in range(s)}
    Cstage=Ctime=Cstore=Q(0)
    for G0 in grp.values():
        w=sum(b[i]for i in G0);i=G0[0]
        # Only merge stages with identical computational row and clock tape.
        assert all(sig[j]==sig[i]for j in G0)
        Cstore+=w*w
        if any(A[i]):Cstage+=w*w
        if sum(A[i])!=0:Ctime+=w*w
    # Identical multiplication operands give identical rounding error up to sign,
    # even if the coefficients occur in different output terms.
    if grouped:
        vals=defaultdict(lambda:Q(0))
        for i,v in enumerate(b):
            if v and not power(v):vals[(cls[i],abs(v))]+=v
        Cproduct=sum(v*v for v in vals.values())
    else:Cproduct=sum(v*v for v in b if v and not power(v))
    bb=[v for v in b if v];p=Q(0);prefix=Q(0)
    for j,v in enumerate(bb):
        p+=v
        if j:prefix+=p*p
    return {'output2':Cproduct+prefix,'product2':Cproduct,'prefix2':prefix,
            'stage2':Cstage,'time2':Ctime,'store2':Cstore,'sumSigned2':sum(b)**2,
            'distinctStageTapes':len(classes),'duplicateGroups':[v for v in grp.values()if len(v)>1]}
def exact_energies(theory):
    res={}
    for m,z in INV.items():
        T=z['tab'];a=small_energy(T,False);b=small_energy(T,True);t=theory[m]['squaredExact']
        assert a['output2']==Q(t['outputEnergy']) and a['stage2']==Q(t['stageAddEnergy']) and a['store2']==Q(t['bNorm2Energy'])
        zz={'exact':{'independent':a,'grouped':b}}
        for q in BITS:
            R=roundT(T,q);zz[str(q)]={'independent':small_energy(R,False),'grouped':small_energy(R,True)}
        res[m]={q:{k:{x:(str(v)if isinstance(v,G.mpq)else v)for x,v in y.items()}for k,y in z0.items()}for q,z0 in zz.items()}
    return res
def Efloat(E,m,q,k):
    z=E[m][str(q)][k];return {n:float(Q(v))for n,v in z.items()if n.endswith('2')}
def ctx(z,x,t,mesh,mode='independent',const=None):
    step=z['sumSigned2'] if mesh!='base' else 0.
    ss=z['store2'] if mode!='allCoherentStore' else z['sumSigned2']
    if mode=='noStore':ss=0.
    extra=x*z['stage2']+t*z['time2']+ss+step
    out=z['output2']/6 if const is None else const*const
    return math.sqrt(max(0,out+extra/6))
def pred_table(names,cases,scales,en,theory,const,quant):
    P=defaultdict(list)
    for sp in cases:
        v=defaultdict(list)
        for q in BITS:
            x,t=scales[sp['id']][str(q)];a=defaultdict(list)
            for mesh in MESH:
                o=defaultdict(list)
                for m in names:
                    r=Efloat(en,m,q,'independent');g=Efloat(en,m,q,'grouped');d=Efloat(en,m,'exact','independent')
                    s=theory[m]['rms'];c=const[m][str(q)]
                    b={
                      'sumAbsB':s['sumBSquare'],'bL2':s['bNorm2Energy'],'directConstantRNE':2*c['constantRMS'],
                      'staticExact':math.sqrt((d['output2']+d['stage2']+d['store2'])/6),
                      'staticRounded':math.sqrt((r['output2']+r['stage2']+r['store2'])/6),
                      'contextExact':ctx(d,x,t,mesh),'contextRounded':ctx(r,x,t,mesh),
                      'contextGrouped':ctx(g,x,t,mesh),
                      'contextGroupedHybrid':ctx(g,x,t,mesh,const=2*c['constantRMS']),
                      'contextAllCoherentStore':ctx(g,x,t,mesh,'allCoherentStore'),
                      'contextNoStore':ctx(g,x,t,mesh,'noStore'),
                      'circleOracle':s['circleWithOracle'],'negativeIntervalOracle':s['negativeIntervalWithOracle'],
                      'formatQ1':abs(float(Q(quant[m]['sweep'][str(q)]['Q1'])))}
                    z=quant[m]['phaseMoments']['g1'];b['phaseQ1']=math.sqrt(float(Q(z['second'])))if z['available'] else np.nan
                    for k,z in b.items():o[k].append(z)
                for k,z in o.items():a[k].append(z)
            for k,z in a.items():v[k].append(z)
        for k,z in v.items():P[k].append(z)
    return {k:np.array(v,float)for k,v in P.items()}
def load_dataset(raw,scale,tag,exclude=False):
    cs=[]
    for s in raw['models']:
        if exclude and s['id']in ALIASES:continue
        cs.append(dict(s,structural_key=s['duplicate_group'],panel=tag))
    return dict(tag=tag,cases=cs,scale=scale,inventory=raw['methods'],data={tuple(r[:5]):r[5:]for r in raw['data']},statistics=raw['statistics'],channels=raw['channels'],draws=raw['draws'])
def array(ds,names,chan,stat,rep=0):
    j=ds['statistics'].index(stat);d=ds['data']
    return np.array([[[[d[s['id'],m,q,h,chan][rep][j]for m in names]for h in MESH]for q in BITS]for s in ds['cases']],float)
def wcase(ds,ii=None):
    z=ds['cases'] if ii is None else [ds['cases'][i]for i in ii]
    return old.bw([old.case_key(s)for s in z])
def metric(ds,names,actual,pred):
    pairs=pairs_for(names);wp=pairweights(names,pairs);w=np.repeat(wcase(ds),len(BITS)*len(MESH))/len(BITS)/len(MESH)
    Y=old.target_pair(actual.reshape(-1,len(names)),pairs);P=old.target_pair(pred.reshape(-1,len(names)),pairs)
    return old.metrics(Y,P,w,wp)
def percell(ds,names,E,P):
    W=wcase(ds)[:,None,None,None]*methodweights(names)[None,None,None,:]/len(BITS)/len(MESH)
    v=np.divide(E,P,out=np.full_like(E,np.nan),where=(P>0)&(E>0)&np.isfinite(P)&np.isfinite(E))
    q=wtquant(v,W);log=logarr(v);good=np.isfinite(log);ww=W*good
    return {'observedOverPredicted':q,'coverage':float(ww.sum()),'logRMSE':float(math.sqrt(np.sum(ww*np.where(good,log*log,0))/ww.sum()))if ww.sum() else None}
def diag(ds,names,P):
    ans={};families=[INV[m]['family']for m in names];wp=pairweights(names,pairs_for(names));w=wcase(ds);W=w[:,None,None,None]*methodweights(names)[None,None,None,:]/len(BITS)/len(MESH)
    for c in ds['channels']:
        E=array(ds,names,c,'rms');S=array(ds,names,c,'centeredRms');B=array(ds,names,c,'biasNorm');a=array(ds,names,c,'rms',1);b=array(ds,names,c,'rms',2)
        assert np.max(abs(E*E-S*S-B*B)/np.maximum(E*E,1e-300))<3e-7
        q0=metric(ds,names,a,b);pp=old.target_pair(E.reshape((-1,len(names))),pairs_for(names));ratio=np.divide(pp[:,:,0],pp[:,:,1],out=np.full(pp[:,:,0].shape,np.nan),where=pp[:,:,1]>0)
        ratio=np.maximum(ratio,1/ratio);pw=np.repeat(w,len(BITS)*len(MESH))[:,None]/len(BITS)/len(MESH)*wp[None,:]
        o={'halfRMSAgreement':q0['rank'],'betweenMethodRMSRatio':wtquant(ratio,pw),'biasOverRMS':wtquant(np.divide(B,E,out=np.full_like(E,np.nan),where=E>0),W),
           'scores':{}}
        for k,v in P.items():
            z=dict(rms=metric(ds,names,E,v),centered=metric(ds,names,S,v))
            if c.endswith('Increment') and (k.startswith('context')or k.startswith('static')):
                z['absoluteRMS']=percell(ds,names,E,v);z['absoluteCentered']=percell(ds,names,S,v)
            o['scores'][k]=z
        # The final-state channel has a different normalization; no absolute
        # increment-energy calibration is claimed here.
        ans[c]=o
    A=array(ds,names,'fullIncrement','rms');B=array(ds,names,'oracleIncrement','rms')
    ans['fullOverOracleIncrement']=wtquant(np.divide(A,B,out=np.full_like(A,np.nan),where=B>0),W)
    return ans
def folds(train,test,kind):
    if kind=='source':return [(list(range(len(train['cases']))),list(range(len(test['cases']))))]
    out=[]
    for d in sorted({old.dom(s)for s in test['cases']}):
        excl={d}if train is test else set(old.CROSS.get(d,(d,)))
        ti=[j for j,s in enumerate(train['cases'])if old.dom(s)not in excl];ei=[j for j,s in enumerate(test['cases'])if old.dom(s)==d]
        if ti and ei:out.append((ti,ei))
    return out
def abs_calibrate(train,test,names,A,B,X,Y,kind):
    # A,B are actual train/test; X,Y score train/test. Fit one scale factor
    # on other entire domains/sources and other families, never on test family.
    Z=np.full_like(B,np.nan);ff=[];fam=[INV[m]['family']for m in names]
    for ti,ei in folds(train,test,kind):
        w=wcase(train,ti)
        for f in set(fam):
            ii=[i for i,g in enumerate(fam)if g!=f]
            if len({fam[i]for i in ii})<3:continue
            jj=[i for i,g in enumerate(fam)if g==f]
            ww=w[:,None,None,None]*methodweights([names[i]for i in ii])[None,None,None,:]/len(BITS)/len(MESH)
            z=logarr(A[ti][:,:,:,ii])-logarr(X[ti][:,:,:,ii]);ok=np.isfinite(z);den=np.sum(ww*ok)
            if not den:continue
            b=float(np.sum(ww*np.where(ok,z,0))/den);ff.append(math.exp(b))
            for i in ei:Z[i,:,:,jj]=Y[i,:,:,jj]*math.exp(b)
    if not ff:return None
    return dict(percell(test,names,B,Z),scaleRange=[min(ff),max(ff)],fits=len(ff))
def logpair(x,pairs):return np.stack([logarr(x[...,i])-logarr(x[...,j])for i,j in pairs],axis=-1)
def pairslope_calibrate(train,test,names,A,B,X,Y,kind):
    pairs=pairs_for(names);parents=[old.pair_key(names[i],names[j])for i,j in pairs];T=logpair(A,pairs);P=logpair(X,pairs);E=logpair(B,pairs);V=logpair(Y,pairs);Z=np.full_like(E,np.nan)
    coeff=[]
    for ti,ei in folds(train,test,kind):
        w=wcase(train,ti)
        for f in set(parents):
            tr=[j for j,g in enumerate(parents)if not(set(g)&set(f))];te=[j for j,g in enumerate(parents)if g==f]
            if len({x for j in tr for x in parents[j]})<3:continue
            ww=w[:,None,None,None]*old.bw([(parents[j],)for j in tr])[None,None,None,:]/len(BITS)/len(MESH)
            a=T[ti][...,tr];b=P[ti][...,tr];ok=np.isfinite(a)&np.isfinite(b);a,b=np.where(ok,a,0),np.where(ok,b,0)
            den=np.sum(ww*b*b)
            if not den:continue
            beta=float(np.sum(ww*a*b)/den);coeff.append(beta)
            for i in ei:Z[i,:,:,te]=beta*V[i,:,:,te]
    if not coeff:return None
    W=wcase(test)[:,None,None,None]*pairweights(names,pairs)[None,None,None,:]/len(BITS)/len(MESH);ok=np.isfinite(E)&np.isfinite(Z);good=np.isfinite(E);e=np.where(ok,E,0);d=np.where(ok,E-Z,0);den=np.sum(W*e*e)
    rankmask=ok&(abs(E)>1e-10);rk=np.sum(W*rankmask)
    return {'logR2':float(1-np.sum(W*d*d)/den)if den else None,'coverage':float(np.sum(W*ok)/np.sum(W*good)),
            'rank':float(np.sum(W*np.where(rankmask,(1+np.sign(E)*np.sign(Z))/2,0))/rk)if rk else None,
            'slopeRange':[min(coeff),max(coeff)],'fits':len(coeff)}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=HERE/'arithmetic-validation.json.gz');a=p.parse_args()
    raw=read(F/'roundoff-distributions.json.gz');gap=read(F/'roundoff-gap-distributions.json.gz')
    D=load_dataset(raw,read(F/'roundoff-problem-scales.json')['scales'],'discovery')
    H=load_dataset(gap,read(F/'roundoff-gap-problem-scales.json')['scales'],'holdout',True)
    assert len(D['cases'])==28 and len(H['cases'])==13
    th=read(TH/'roundoff-energy'/'energy-scores.json');const=read(F/'constant-results.json')['scores'];quant=read(HERE/'quantization.json.gz')['methods']
    en=exact_energies(th)
    out={'models':{'discovery':len(D['cases']),'holdout':len(H['cases']),'excluded':sorted(ALIASES)},'roundedTapeEnergies':en,'panels':{}}
    for p in ORDERS:
        names=METHODS[p];pub=[m for m in names if INV[m]['group']=='published'];pos=[m for m in pub if sum(map(abs,INV[m]['tab'][1]))==1]
        o={}
        for label,N in [('all',names),('published',pub),('positive',pos)]:
            if len(N)<2 or not pairs_for(N):continue
            X=pred_table(N,D['cases'],D['scale'],en,th,const,quant);d=diag(D,N,X)
            z={'methods':N,'discovery':d,'calibration':{}}
            Y=None
            if all(m in H['inventory']for m in N):
                Y=pred_table(N,H['cases'],H['scale'],en,th,const,quant);z['holdout']=diag(H,N,Y)
            for c in ('oracleIncrement','fullIncrement'):
                A=array(D,N,c,'rms');B=array(H,N,c,'rms')if Y else None
                qq={}
                for k in ('contextRounded','contextGrouped','contextGroupedHybrid'):
                    a0={'discovery/domain/abs':abs_calibrate(D,D,N,A,A,X[k],X[k],'domain'),
                       'discovery/domain/pair':pairslope_calibrate(D,D,N,A,A,X[k],X[k],'domain')}
                    if Y:
                        for mode in ('source','domain'):
                            a0['holdout/'+mode+'/abs']=abs_calibrate(D,H,N,A,B,X[k],Y[k],mode)
                            a0['holdout/'+mode+'/pair']=pairslope_calibrate(D,H,N,A,B,X[k],Y[k],mode)
                    qq[k]=a0
                z['calibration'][c]=qq
            o[label]=z
            for tag in ('discovery','holdout'):
                if tag not in z:continue
                a0=z[tag]['oracleIncrement'];print('p',p,label,tag,'half',a0['halfRMSAgreement'],'bias',a0['biasOverRMS'],flush=True)
                for k in ('staticExact','contextExact','contextRounded','contextGrouped','contextGroupedHybrid','contextAllCoherentStore'):
                    v=a0['scores'][k];print(' ',k,v['rms']['rank'],v['rms']['logR2'],v['absoluteRMS']['observedOverPredicted'],flush=True)
        out['panels'][str(p)]=o
    with gzip.GzipFile(a.output,'wb',mtime=0)as f:f.write(json.dumps(out,separators=(',',':'),sort_keys=True,allow_nan=False).encode())
