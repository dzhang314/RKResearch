#!/usr/bin/env python3
"""Replay every native result in IEEE MPFR, audit references and aggregate errors."""
from common import *
from enclose import audit,round_audit
from energy import predictions
import argparse,gzip,numpy as np,time
from collections import defaultdict
HI=(192,320)
FLOOR=2.**-130
def norm(v):return G.sqrt(sum(x*x for x in v))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def bitsline(f):
    a=list(map(str,f.readline().decode().split()))
    if len(a)<4:raise ValueError('ended too early')
    idx,pol,flags=map(int,a[:3]);return idx,pol,flags,[int(x,16)for x in a[3:]]
def refs(T,P,t,y,h,pr,trace=False,grid=None):
    with G.context(precision=pr):
        V=casttab(T,G.mpfr);hh=G.mpfr(h);yy=tuple(map(G.mpfr,y));tt=G.mpfr(t)
        if grid is None:return step(V,P,tt,yy,hh,trace=trace)
        for ti in grid:
            inc,yy=step(V,P,G.mpfr(ti),yy,hh)
        return inc,yy
def mp_replay(T,P,t,y,h,fmt,native,grid=None):
    exact=0;zeros=0
    with G.context(G.ieee(fmt)) as ctx:
        V=casttab(T,G.mpfr);tt=G.mpfr(t);hh=G.mpfr(h);yy=tuple(map(G.mpfr,y))
        for pol,expected in enumerate(native):
            if grid is None:r=step(V,P,tt,yy,hh,pol)
            else:
                rr=yy
                for ti in grid:
                    d0,rr=step(V,P,G.mpfr(ti),rr,hh,pol)
                r=(d0,rr)
            got=[bits_native(x,fmt)for v in r for x in v]
            assert len(got)==len(expected)
            assert all(samebits(a,b,fmt)for a,b in zip(got,expected)),(fmt,pol,got,expected)
            zeros+=sum(a!=b for a,b in zip(got,expected))
            exact+=len(got)
        assert not(ctx.overflow or ctx.underflow or ctx.divzero or ctx.invalid),(fmt,ctx)
    return exact,zeros

def stats(E):
    v=np.array(E,float)
    nrm=np.linalg.norm(v,axis=1)
    rms=math.sqrt(np.mean(nrm*nrm));bias=float(np.linalg.norm(v.mean(axis=0)))
    center=math.sqrt(max(0.,rms*rms-bias*bias))
    return {'rms':rms,'centeredRms':center,'bias':bias,'median':float(np.median(nrm)),'q90':float(np.quantile(nrm,.9)),'max':float(max(nrm)),'unresolved':int(np.sum(nrm==0))}
def normalized(native,R0,R1,fmt):
    p=FORMATS[fmt][0];u=G.exp2(-p);channels=[]
    nrm=[norm(R1[0]),norm(R1[1])]
    assert all(v>0 for v in nrm)
    c=[np.array([float(x/(u*n))for x in diff(a,b)])for a,b,n in zip(R1[:2],R0[:2],nrm)]
    c=[np.where(abs(x)<FLOOR,0.,x)for x in c]
    for row in native:
        d=len(row)//2;v=[tuple(G.mpfr(bits_q(x,fmt))for x in row[:d]),tuple(G.mpfr(bits_q(x,fmt))for x in row[d:])]
        a=[np.array([float(z/(u*n))for z in diff(x,y)])for x,y,n in zip(v,R1[:2],nrm)]
        a=[np.where(abs(x)<FLOOR,0.,x)for x in a]
        channels.append([a[0],a[1],a[0]+c[0],a[1]+c[1]])
    return c,channels,[float(x)for x in nrm]

def better(a,b):
    a,b=float(a),float(b);n=max(a,b)
    return 0 if not n or abs(a-b)<=n*1e-12 else (-1 if a<b else 1)

def cell(rows):
    # State rows [coefficient vectors, actual per policy channels, reference norms,
    # energy predictions, native bit patterns].
    E=np.array([r[1]for r in rows],float);C=np.array([r[0]for r in rows],float)
    norms=np.linalg.norm(E,axis=-1);Q=np.array([r[3]for r in rows],object)
    out={'N':len(rows),'coefficient':[stats(C[:,j])for j in range(2)],'policies':[]}
    for p in range(4):
        pred=np.array([r[3][p][1]for r in rows],float)
        st=np.array([r[3][p][0]for r in rows],float)
        o={'channels':[stats(E[:,p,j,:])for j in range(4)],'staticRMS':math.sqrt(np.mean(st*st)),
           'predictedRMS':np.sqrt(np.mean(pred*pred,axis=0)).tolist()}
        if len(rows)==32:
            o['halves']=[{'channels':[stats(E[a:b,p,j,:])for j in range(4)],
                          'staticRMS':math.sqrt(np.mean(st[a:b]**2)),
                          'predictedRMS':np.sqrt(np.mean(pred[a:b]*pred[a:b],axis=0)).tolist()}
                         for a,b in ((0,16),(16,32))]
        o['compareSeparate']=[ [sum(better(x,y)==v for x,y in zip(norms[:,p,j],norms[:,0,j]))for v in (-1,0,1)]for j in range(4)]
        o['bitChange']=[sum(r[4][p][a:b]!=r[4][0][a:b]for r in rows)for a,b in ((0,len(rows[0][4][0])//2),(len(rows[0][4][0])//2,len(rows[0][4][0])))]
        out['policies'].append(o)
    out['referenceNormRange']=[[min(r[2][i]for r in rows),max(r[2][i]for r in rows)]for i in range(2)]
    return out

def process(fmt,glob,only_model=None):
    label=('global'if glob else 'local')+str(fmt);P={m['index']:PROGS[m['index']]for m in MODELS}
    outfile=BASE/(label+'-cells.json.gz');report={'format':fmt,'global':glob,'records':0,'nativeCoordinatesReplayed':0,'signedZeroDifferences':0,'independentRationalSteps':0,'independentRationalZeroDifferences':0,'directedIntervals':0,'maxDirectedIntervalWidth':0.,'maxHPReferenceDifference':0.,'maxHPRelativeDifference':0.,'dyadicEqualityChecks':0,'MPFR':G.mpfr_version(),'gmpy2':G.version()}
    allrows=[];pending=[];oldkey=None;now=time.monotonic();lastmodel=None
    with gzip.open(BASE/(label+'.native.gz'),'rb')as f, G.context(precision=384):
        for idx,(m,v,a,st,N,h)in enumerate(cases(fmt,glob)):
            model=m['id'];name=next(k for k,q in METHODS.items()if q['index']==v['index']);p=P[m['index']]
            native=[]
            for j in range(4):
                ii,jj,flags,row=bitsline(f);assert (ii,jj,flags)==(idx,j,0)
                native.append(row)
            assert all(len(row)==2*p.d for row in native)
            if only_model is not None and m['index']!=only_model:continue
            if ispow2(h):
                assert native[0]==native[2]and native[1]==native[3],(fmt,idx)
                report['dyadicEqualityChecks']+=2
            t,y=inputs(st,fmt);T0=table(v);T1=table(v,fmt)
            grid=[format_bits_q(t+i*h,fmt) if p.has_time else t for i in range(N)] if glob else None
            n,z=mp_replay(T1,p,t,y,h,fmt,native,grid)
            report['nativeCoordinatesReplayed']+=n;report['signedZeroDifferences']+=z
            report['records']+=4
            if not glob and st['id'] in (0,16):
                for j,row in enumerate(native):
                    report['independentRationalZeroDifferences']+=round_audit(T1,p,t,y,h,fmt,j,row)
                    report['independentRationalSteps']+=1
            A=[refs(T0,p,t,y,h,bb,grid=grid)for bb in HI]
            B=[refs(T1,p,t,y,h,bb,trace=(not glob and bb==HI[-1]),grid=grid)for bb in HI]
            for S in (A,B):
                for j in range(2):
                    err=norm(diff(S[0][j],S[1][j]));den=norm(S[1][j])
                    report['maxHPReferenceDifference']=max(report['maxHPReferenceDifference'],float(err))
                    report['maxHPRelativeDifference']=max(report['maxHPRelativeDifference'],float(err/den)if den else 0.)
            if not glob and st['id'] in (0,16):
                for Tv,R in ((T0,A[-1]),(T1,B[-1])):
                    width=audit(Tv,p,t,y,h,R)
                    report['maxDirectedIntervalWidth']=max(report['maxDirectedIntervalWidth'],width)
                    report['directedIntervals']+=1
            assert report['maxHPRelativeDifference']<2.**-140,(fmt,idx,report)
            q,c,nrm=normalized(native,A[-1],B[-1],fmt)
            pred=predictions(T1,p,t,y,h,B[-1])if not glob else None
            if not glob:
                R=[q,c,nrm,pred,native]
                key=(model,name,a)
                if oldkey is not None and oldkey!=key:
                    assert len(pending)==32
                    allrows.append(dict(model=oldkey[0],method=oldkey[1],step=oldkey[2],**cell(pending)))
                    pending=[]
                pending.append(R);oldkey=key
            else:
                # Global references measure endpoint arithmetic/coeff error
                # over the whole stored-table recurrence; the final increment is only a diagnostic.
                allrows.append(dict(model=model,method=name,step=a,state=st['id'],N=N,
                    coefficient=[list(map(float,r))for r in q],channels=[[list(map(float,s))for s in w]for w in c],
                    referenceNorms=nrm,bitChanged=[native[j]!=native[0]for j in range(4)]))
            if model!=lastmodel:
                if lastmodel is not None:print(label,lastmodel,report['records'],'records',round(time.monotonic()-now,1),'seconds',flush=True)
                lastmodel=model
        assert not f.read(1)
    if pending:assert len(pending)==32;allrows.append(dict(model=oldkey[0],method=oldkey[1],step=oldkey[2],**cell(pending)))
    if only_model is not None:outfile=BASE/f'{label}-chunk{only_model:02d}.json.gz'
    with gzip.GzipFile(outfile,'wb',mtime=0)as f:f.write(json.dumps({'report':report,'cells':allrows},separators=(',',':'),sort_keys=True,allow_nan=False).encode())
    if only_model is None:dump(BASE/(label+'-replay.json'),report)
    print(label,report,'seconds',round(time.monotonic()-now,1),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('format',type=int,choices=[32,64]);a.add_argument('--global-mode',action='store_true');a.add_argument('--model',type=int);q=a.parse_args()
    process(q.format,q.global_mode,q.model)
