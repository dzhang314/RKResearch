#!/usr/bin/env python3
"""Analytic ordinary-sample convergence and stable streaming confluent-limit maps."""
from series_tape import *
from pathlib import Path
import math,json,gzip,statistics,collections
# Import canonical polynomial implementation packet or its still-local draft.
POLY=HERE.parent/'erk-near-order-hermite-newton-implementation'
if not POLY.exists():POLY=HERE.parent/'hermite-newton-implementation'
sys.path.insert(0,str(POLY))
from newton_map import table,base,rowmat,rowvec,cast,roundrep,lin,RESEARCH
ATLAS=RESEARCH/'erk-accuracy-measures-application-atlas'
sys.path.insert(0,str(ATLAS));from jet import compile_model,taylor
IDS=(0,3,6,7,9,10,12,14,16,17,23,24,25,26,28,30,33,34,36,41,44,47)
ORDERS=(7,8,9,12,16);GRID=(8,24,48);PREC=(11,24,53,113)

def gzread(p):
    with gzip.open(p,'rt')as f:return json.load(f)
def gzwrite(p,z):
    with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def norm(v):
    with G.context(precision=256):return G.sqrt(sum((G.mpfr(x)**2 for x in v),G.mpfr(0)))
def dif(a,b):return tuple(x-y for x,y in zip(a,b))
def rel(a,b,d):
    n=norm(dif(a,b))
    if not n:return None
    with G.context(precision=256):return float(G.log2(n/d))
def lg(x):
    if not x:return None
    with G.context(precision=96):return float(G.log2(G.mpfr(x)))
def ratq(x,bits):
    with G.context(precision=bits):return Q(G.mpfr(x))
def stepcheck(y):
    for x in y:guard(x)

def flow(P,t,y,h,N,bits,sub):
    with G.context(precision=bits):
        y=tuple(map(G.mpfr,y));t=G.mpfr(t);dt=G.mpfr(h)/sub
        for j in range(sub):y=taylor_step(P,t+j*dt,y,dt,N)
    return tuple(map(Q,y))
def ref(P,t,y,h):
    for sub in (1,2,4,8,16):
        a=flow(P,t,y,h,64,448,sub);b=flow(P,t,y,h,88,640,2*sub)
        d=norm(dif(a,b));scale=1+norm(b)
        if d<=scale*G.mpfr(2)**-250:
            c=flow(P,t,y,h,104,768,4*sub)
            e=norm(dif(b,c))
            if e<=scale*G.mpfr(2)**-250:
                floor=64*max(d,e)+scale*G.mpfr(2)**-400
                return c,dict(substeps=[sub,2*sub,4*sub],a_b_log2=lg(d),b_c_log2=lg(e),heuristic_floor=str(Q(floor)))
    raise DomainGuard('unresolved independent Taylor refinement')
def prior_ref_check(f,t,y,h,truth):
    for sub in (4,8,16):
        with G.context(precision=256):
            v=tuple(map(G.mpfr,y));t0=G.mpfr(t);dt=G.mpfr(h)/sub
            for j in range(sub):v=taylor(f,t0+j*dt,v,dt,30)
        z=norm(dif(tuple(map(Q,v)),truth))
        if z<=G.mpfr(2)**-100*(1+norm(truth)):return dict(log2=lg(z),substeps=sub)
    raise DomainGuard('independent prior Taylor check failed')

def prep():
    allspec=json.loads((ATLAS/'catalog.json').read_text());specs={i:allspec[i]for i in IDS}
    path=HERE/'cases.json.gz'
    records=gzread(path)if path.exists()else []
    if len(records)!=4*len(IDS):
        for i,s in specs.items():
            if sum(r['model']==i for r in records)==4:continue
            records=[r for r in records if r['model']!=i]
            P=Program(s);f=compile_model(s);H=Q(s['h']);y0=tuple(map(Q,s['x0']))
            assert all(ratq(x,11)==x for x in y0),s['id']
            # The second workload is an exactly representable dyadic state near
            # the flow at 2H, not an exact continuation of the first.
            a,_=ref(P,Q(0),y0,2*H)
            y1=tuple(ratq(x,8)for x in a)
            for j,t,y in ((0,Q(0),y0),(1,2*H,y1)):
                for k,h in ((0,H/2),(1,H/16)):
                    z,m=ref(P,t,y,h)
                    independent=prior_ref_check(f,t,y,h,z)if j==0 and k==0 else None
                    records.append(dict(model=i,state=j,step=k,t=str(t),y=list(map(str,y)),h=str(h),endpoint=list(map(str,z)),reference=m,independent=independent))
            print('analytic refs',i,s['id'],flush=True)
            gzwrite(path,records)
    records.sort(key=lambda r:(IDS.index(r['model']),r['state'],r['step']))
    assert len(records)==4*len(IDS),len(records)
    progs={i:Program(s)for i,s in specs.items()};cases=[]
    for r in records:
        i=r['model'];y=tuple(map(Q,r['y']));truth=tuple(Q(x)-v for x,v in zip(r['endpoint'],y))
        den=norm(truth);assert den
        with G.context(precision=256):floor=G.mpfr(Q(r['reference']['heuristic_floor']))/den
        cases.append(dict(mi=i,state=r['state'],step=r['step'],P=progs[i],t=Q(r['t']),y=y,h=Q(r['h']),truth=truth,den=den,floor=lg(floor)))
    return specs,records,cases

def limit_table(p):
    A,b,_A1,_b1,blocks,pole=base(p)
    ix=[];e=[Q(0)]*p;off=0
    for bi,n in enumerate(blocks):
        ix.extend((bi,off,j)for j in range(n));e[off]=1;off+=n
    aa=rowmat(A);bb=rowvec(b)
    c=tuple(sum((x*e[j]for j,x in row),Q(0))for row in aa)
    return aa,bb,tuple(ix),c

def eval_limit(tab,case,bits,stored_precision=None):
    A,b,ix,c=tab;P=case['P'];d=P.d
    if stored_precision is not None:
        A,b=roundrep((A,b),'raw',stored_precision)
    try:
        with G.context(precision=bits):
            A,b=cast((A,b),'raw',G.mpfr);cc=tuple(map(G.mpfr,c))
            t=G.mpfr(case['t']);h=G.mpfr(case['h']);y=tuple(map(G.mpfr,case['y']));z=G.mpfr(0);zy=(z,)*d
            K=[];tapes=[];ops=0
            for i,row in enumerate(A):
                bi,off,j=ix[i]
                if j==0:tapes.append(P.tape())
                V=y if j==0 else zy
                if row:V=tuple(x+h*a for x,a in zip(V,lin(row,K,d,z)));ops+=2*d*len(row)+2*d
                stepcheck(V);tc=(t if not j else z)+h*cc[i];ops+=2
                f=tapes[bi].push(V,tc);stepcheck(f);K.append(f)
            out=tuple(h*a for a in lin(b,K,d,z));stepcheck(out);ops+=2*d*len(b)+d
            work=(ops+sum(T.ops for T in tapes),sum(T.trans for T in tapes))
        return tuple(map(Q,out)),'ok',work
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:return None,str(e),None

def eval_ordinary(tab,mode,case,bits,stored_precision=None):
    rep=tab[mode];P=case['P'];d=P.d;ix=tab['ix']
    # Clock array stored separately, as conventional nonautonomous implementation.
    c=tuple(sum((a for j,a in row),Q(0))for row in tab['raw'][0])
    if stored_precision is not None:
        rep=roundrep(rep,mode,stored_precision);c=tuple(ratq(a,stored_precision)for a in c)
    try:
        with G.context(precision=bits):
            rr=cast(rep,mode,G.mpfr);A,b=rr[:2];cc=tuple(map(G.mpfr,c))
            t=G.mpfr(case['t']);h=G.mpfr(case['h']);y=tuple(map(G.mpfr,case['y']));z=G.mpfr(0);zy=(z,)*d
            K=[];Y=[];ops=trans=0
            for i,row in enumerate(A):
                bi,off,j=ix[i];V=y if mode=='raw'or j==0 else zy
                if row:V=tuple(x+h*a for x,a in zip(V,lin(row,K,d,z)));ops+=2*d*len(row)+2*d
                stepcheck(V);Y.append(V)
                if mode=='sample':
                    tr=rr[2][i];V=tuple(lin(tr,Y,d,z));ops+=2*d*len(tr);stepcheck(V)
                T=P.tape();v=T.push(V,t+h*cc[i]);ops+=2+T.ops;trans+=T.trans
                if mode=='sample'and j:
                    s=lin(tr[:-1],K,d,z);v=tuple((a-b)/tr[-1][1]for a,b in zip(v,s));ops+=2*d*len(tr[:-1])+2*d
                stepcheck(v);K.append(v)
            out=tuple(h*x for x in lin(b,K,d,z));stepcheck(out);ops+=2*d*len(b)+d
        return tuple(map(Q,out)),'ok',(ops,trans)
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:return None,str(e),None

def main():
    specs,records,cases=prep()
    lim=gzread(HERE/'limit-cells.json.gz')if (HERE/'limit-cells.json.gz').exists()else []
    finite=gzread(HERE/'finite-cells.json.gz')if (HERE/'finite-cells.json.gz').exists()else []
    mapchecks=gzread(HERE/'map-checks.json.gz')if (HERE/'map-checks.json.gz').exists()else []
    for p in ORDERS:
        tab=limit_table(p);ideal=[]
        limitComplete=sum(r['p']==p for r in lim)==len(cases)*len(PREC)
        if not limitComplete:lim=[r for r in lim if r['p']!=p]
        for c in cases:
            z,st,w=eval_limit(tab,c,512);assert st=='ok',(p,c['mi'],c['state'],st)
            z2,st2,_=eval_limit(tab,c,640);assert st2=='ok'
            e=rel(z,z2,c['den']);assert e is None or e<-340
            ideal.append(z2)
            if limitComplete:continue
            tr=rel(z2,c['truth'],c['den'])
            for q0 in PREC:
                s,ss,_=eval_limit(tab,c,640,q0);a,aa,cost=eval_limit(tab,c,q0,q0)
                row=dict(p=p,q=q0,model=c['mi'],state=c['state'],step=c['step'],status=aa,
                         storageStatus=ss,trunc=tr,ref_floor=c['floor'],
                         truncResolved=tr is not None and tr>c['floor']+4,
                         ops=w[0],trans=w[1])
                if s is not None:row['storage']=rel(s,z2,c['den'])
                if a is not None:
                    row['implemented']=rel(a,z2,c['den']);row['total']=rel(a,c['truth'],c['den'])
                    row['totalResolved']=row['total'] is not None and row['total']>c['floor']+4
                    if s is not None:row['arithmetic']=rel(a,s,c['den'])
                lim.append(row)
        gzwrite(HERE/'limit-cells.json.gz',lim)
        print('analytic limit',p,'rows',len(lim),'guards',sum(r['status']!='ok'for r in lim),flush=True)
        for k in GRID:
            if (sum(r['p']==p and r['k']==k for r in finite)==len(cases)*2*len(PREC)
                and sum(r['p']==p and r['k']==k for r in mapchecks)==len(cases)*2):continue
            finite=[r for r in finite if (r['p'],r['k'])!=(p,k)]
            mapchecks=[r for r in mapchecks if (r['p'],r['k'])!=(p,k)]
            finite_tab=table(p,k);pref=640+4*finite_tab['pole']*k
            for ci,c in enumerate(cases):
                hi={}
                for mode in ('raw','sample'):
                    hi[mode],st,w=eval_ordinary(finite_tab,mode,c,pref)
                    rr=dict(p=p,k=k,model=c['mi'],state=c['state'],step=c['step'],mode=mode,idealStatus=st,
                            ops=w[0]if w else None,trans=w[1]if w else None)
                    if hi[mode] is not None:
                        rr['limitDifference']=rel(hi[mode],ideal[ci],c['den'])
                        rr['trunc']=rel(hi[mode],c['truth'],c['den'])
                    mapchecks.append(rr)
                    for q0 in PREC:
                        a,st,cost=eval_ordinary(finite_tab,mode,c,q0,q0)
                        row=dict(p=p,k=k,q=q0,mode=mode,model=c['mi'],state=c['state'],step=c['step'],
                                 status=st,idealStatus=rr['idealStatus'],ref_floor=c['floor'])
                        if w:row['ops'],row['trans']=w
                        if a is not None:
                            row['limitDifference']=rel(a,ideal[ci],c['den'])
                            row['total']=rel(a,c['truth'],c['den'])
                            if hi[mode] is not None:row['implemented']=rel(a,hi[mode],c['den'])
                        # Independently evaluate the stored representation for
                        # q53,113, retaining all domain failures.
                        if q0 in (53,113):
                            s,ss,_=eval_ordinary(finite_tab,mode,c,pref,q0);row['storageStatus']=ss
                            if s is not None and hi[mode] is not None:row['storage']=rel(s,hi[mode],c['den'])
                            if s is not None and a is not None:row['arithmetic']=rel(a,s,c['den'])
                        finite.append(row)
                if hi['raw'] is not None and hi['sample'] is not None:
                    e=rel(hi['raw'],hi['sample'],c['den'])
                    assert e is None or e<-200,(p,k,c['mi'],e)
                    mapchecks[-1]['rawSampleDifference']=e
            gzwrite(HERE/'finite-cells.json.gz',finite);gzwrite(HERE/'map-checks.json.gz',mapchecks)
            print('analytic finite',p,k,'rows',len(finite),'guards',sum(r['status']!='ok'for r in finite),flush=True)
if __name__=='__main__':main()
