#!/usr/bin/env python3
"""Paired independent-state finite-precision comparisons, no true-flow truncation solves.
All error channels compare the same supplied q-bit state/time/mesh. The algebraic
optima use certified high-precision rational tableaux (binary coefficient rounding is
certified at every tested precision).
"""
import argparse,sys,gzip,json,hashlib,math,random
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict
import numpy as np
from scipy.integrate import solve_ivp
import gmpy2 as G
from tableaux import load,BITS,HI,CHECK
CHANNELS=('coefficient','arithmetic','oracleArithmetic','finite','oracleFinite','storedFinite','storedArithmetic')
STATS=('rms','p95','biasNorm','centeredRms','zeroFraction')
STEPS=(('base','1'),('small','9/80'))
def point_ensemble(sp,f,draws):
    # New independent seeds, distinct from both the theory's two states and
    # the old order-five expected-roundoff experiment.
    x0=np.array([float(G.mpq(v))for v in sp['x0']]);h0=float(G.mpq(sp['h']))
    for half in range(2):
        sd=int.from_bytes(hashlib.sha256(('rk4-optima-roundoff-v1:'+sp['id']+':'+str(half)).encode()).digest()[:16],'little');rng=random.Random(sd)
        for i in range(draws//2):
            y=x0*np.array([1+rng.uniform(-.125,.125) for _ in x0]);t=2*h0*rng.random()
            if sp['id']=='arclength-fold':y[1]=y[0]-y[0]**3
            with G.context(precision=80):
                sol=solve_ivp(lambda t,x:np.asarray(f(G.mpfr(float(t)),tuple(G.mpfr(float(v)) for v in x)),float),(0,t),y,rtol=2e-13,atol=3e-15,method='DOP853')
            assert sol.success,(sp['id'],half,i,sol.message)
            yield half,t,tuple(map(float,sol.y[:,-1]))
def summarize(data):
    a=np.asarray(data,float);assert a.ndim==2 and np.all(np.isfinite(a))
    mag=np.sqrt(np.mean(a*a,axis=1));avg=a.mean(axis=0)
    return list(map(float,(np.sqrt(np.mean(mag*mag)),np.quantile(mag,.95),np.sqrt(np.mean(avg*avg)),np.sqrt(np.mean((a-avg)**2)),np.mean(mag==0))))
def norm(v):return R.dnorm(v)
def distance(a,b):return norm([z-w for z,w in zip(a,b)])
def prep():
    return {m:{'hi':R.prepared(t,HI,HI),'check':R.prepared(t,CHECK,CHECK),
               'q':{q:tuple(R.prepared(t,q,p)for p in (q,HI,CHECK))for q in BITS}}for m,t in TABS.items()}
def run(sp):
    f=R.field_checked(sp);tabs=prep();ds=defaultdict(list);refmax=0.;fail=[];floor=0;qmin=float('inf');dg=hashlib.sha256();n=0;samples=defaultdict(int)
    for half,t0,y0 in point_ensemble(sp,f,OP.draws):
        for mesh,factor in STEPS:
            for q in BITS:
                with G.context(precision=q,round=G.RoundToNearest):
                    t=G.mpfr(t0);y=tuple(G.mpfr(z)for z in y0);h=G.mpfr(G.mpq(sp['h'])*G.mpq(factor))
                dg.update(repr((half,mesh,q,str(t),tuple(map(str,y)),str(h))).encode()+b'\0')
                with G.context(precision=HI):
                    u=G.mpfr(2)**-q;si=u*abs(h)*norm(f(t,y));assert si>0
                stage={}
                for m,tab in tabs.items():
                    lo,rh,rc=tab['q'][q]
                    try:
                        X,Z=R.step(f,t,y,h,tab['hi'],HI)
                        J,W=R.step(f,t,y,h,rh,HI)
                        K,Y=R.step(f,t,y,h,lo,q)
                        L,_=R.step(f,t,y,h,lo,q,True)
                        with G.context(precision=HI):
                            sz=u*norm(Z);assert sz>0
                            diff=lambda v,w,c:tuple(float((z-j)/c)for z,j in zip(v,w))
                            data=[diff(J,X,si),diff(K,J,si),diff(L,J,si),diff(K,X,si),diff(L,X,si),diff(Y,Z,sz),diff(Y,W,sz)]
                            assert all(math.isfinite(v)for a in data for v in a)
                            if n==0:
                                X2,Z2=R.step(f,t,y,h,tab['check'],CHECK);J2,W2=R.step(f,t,y,h,rc,CHECK)
                                err=max(distance(X,X2)/si,distance(J,J2)/si,distance(Z,Z2)/sz,distance(W,W2)/sz)
                                refmax=max(refmax,float(err))
                            v=float(distance(J,X)/si)
                            if v>0:qmin=min(qmin,v)
                            if v<=1e-40:floor+=1
                        stage[m]=data
                    except (ValueError,ArithmeticError,AssertionError) as ex:
                        fail.append({'sample':n,'mesh':mesh,'bits':q,'method':m,'kind':type(ex).__name__,'detail':str(ex)[:150]})
                # Complete paired comparisons only: a physical/numerical guard
                # failure by any table triggers disclosure and excludes the state
                # for the entire condition, not preferential removal of bad methods.
                if len(stage)!=len(tabs):continue
                samples[q,mesh,half]+=1
                for m,data in stage.items():
                    for k,v in zip(CHANNELS,data):ds[m,q,mesh,k,half].append(v)
        n+=1
    assert refmax<1e-40,(sp['id'],refmax)
    out=[]
    for q in BITS:
        for mesh,_ in STEPS:
            for m in tabs:
                for chan in CHANNELS:
                    a,b=(ds[m,q,mesh,chan,j]for j in (0,1));assert len(a)==samples[q,mesh,0] and len(b)==samples[q,mesh,1]
                    if min(len(a),len(b))==0:continue
                    out.append([sp['id'],m,q,mesh,chan,len(a),len(b),summarize(a+b),summarize(a)[0],summarize(b)[0]])
    return sp['id'],out,dict(id=sp['id'],draws=n,roundedInputDigest=dg.hexdigest(),referenceCheck=refmax,failures=fail,nearZeroCoefficientSamples=floor,leastNonzeroCoefficient=None if not math.isfinite(qmin) else qmin)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--optima',type=Path,required=True);p.add_argument('--manifest',type=Path,required=True);p.add_argument('--atlas-dir',type=Path,required=True);p.add_argument('--distribution-dir',type=Path,default=Path(__file__).resolve().parent.parent);p.add_argument('--draws',type=int,default=192);p.add_argument('--jobs',type=int,default=3);p.add_argument('--models',nargs='*');p.add_argument('--output',type=Path,required=True);OP=p.parse_args();assert OP.draws>=4 and OP.draws%2==0
    sys.path[:0]=[str(OP.distribution_dir.resolve()),str(OP.atlas_dir.resolve())]
    import roundoff_distribution as R
    from jet import compile_model
    R.compile_model=compile_model;R.HI=HI
    TABS,META=load(OP.optima)
    MODEL=[sp for sp in json.load(gzip.open(OP.manifest,'rt'))['models'] if not OP.models or sp['id'] in OP.models]
    rows=[];info=[]
    with ProcessPoolExecutor(max_workers=OP.jobs)as pool:
        for name,r,z in pool.map(run,MODEL):
            rows.extend(r);info.append(z);print(name,len(r),'max ref',z['referenceCheck'],'failed',len(z['failures']),'small coeff',z['nearZeroCoefficientSamples'],flush=True)
    ans=dict(columns=['id','method','bits','mesh','channel','nFirst','nSecond','allStats','rmsFirst','rmsSecond'],statistics=STATS,channels=CHANNELS,bits=BITS,steps=STEPS,methods=META,models=MODEL,draws=OP.draws,reference=info,data=rows)
    def clean(a):
        if isinstance(a,float):return float(f'{a:.11g}')
        if isinstance(a,list):return [clean(z)for z in a]
        if isinstance(a,dict):return {k:clean(z)for k,z in a.items()}
        return a
    with gzip.GzipFile(OP.output,'wb',mtime=0)as f:f.write(json.dumps(clean(ans),allow_nan=False,separators=(',',':')).encode())
