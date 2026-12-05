#!/usr/bin/env python3
"""Multi-horizon exact-lift vs Taylor integration, with convergence-checked flows."""
from pathlib import Path
import sys,json,gzip,math,collections,statistics,argparse
from concurrent.futures import ProcessPoolExecutor,as_completed
import gmpy2 as G
Q=G.mpq;HERE=Path(__file__).resolve().parent
AN=HERE.parent/'erk-near-order-hermite-analytic-jet'
if not AN.exists():AN=HERE.parent/'hermite-analytic-jet'
sys.path.insert(0,str(AN))
from run_analytic import (prep,limit_table,Program,norm,dif,rel,lg,guard,DomainGuard,
                           stepcheck,lin,cast,roundrep,ORDERS,PREC)
from series_tape import taylor_step
from taylor_control import taylor_inc
# Frozen tier design: broad two states at up to 32 H, with refinements in
# high precision; eight diverse regular first-state long-horizon tests.
BASE_ORDERS=(8,9,12,16);BASE_PREC=(24,53,113,320)
LONG_IDS=(3,6,14,17,24,33,36,41)
def gzread(p):
    with gzip.open(p,'rt')as f:return json.load(f)
def gzwrite(p,z):
    with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def path(P,t,y,H,n,sub,degree,bits):
    out=[];reason=None
    try:
        with G.context(precision=bits):
            v=tuple(map(G.mpfr,y));tt=G.mpfr(t);dt=G.mpfr(H)/sub
            for j in range(n):
                for m in range(sub):
                    v=taylor_step(P,tt+(j*sub+m)*dt,v,dt,degree)
                    stepcheck(v)
                out.append(tuple(map(Q,v)))
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:reason=str(e)
    return out,reason
def reference(c,n):
    P,t,y,H=c['P'],c['t'],c['y'],c['H']
    last=None;attempts=[]
    # Separate high-degree, high-precision integrations on different grids.
    # A guard gives only a valid converged prefix, not a classification of the actual IVP.
    for sub in (2,4,8,16):
        a,sa=path(P,t,y,H,n,sub,56,448);b,sb=path(P,t,y,H,n,2*sub,76,640)
        m=min(len(a),len(b));d=[];ok=0
        with G.context(precision=256):
            for x,z in zip(a[:m],b[:m]):
                delta=norm(dif(x,z));scale=1+norm(z)
                if delta>scale*G.mpfr(2)**-210:break
                d.append(str(Q(64*delta+scale*G.mpfr(2)**-400)));ok+=1
        attempts.append(dict(coarseSub=sub,fineSub=2*sub,valid=ok,coarseCompleted=len(a),fineCompleted=len(b),coarseGuard=sa,fineGuard=sb))
        last=(b[:ok],d,sa,sb,sub,len(a),len(b))
        if ok==n:break
        if ok==m and sa and sb: # both paths guard; refine once more for prefix
            continue
    b,d,sa,sb,sub,na,nb=last
    return dict(model=c['mi'],state=c['state'],nMax=n,valid=len(b),coarseSub=sub,fineSub=2*sub,
                coarseCompleted=na,fineCompleted=nb,coarseGuard=sa,fineGuard=sb,attempts=attempts,
                checkpoints=[dict(y=list(map(str,v)),floor=f)for v,f in zip(b,d)])
def case_records():
    _spec,records,cases=prep()
    # Use each state's coarse local record to recover exact H.
    out=[]
    for r in cases:
        if r['step']!=0:continue
        out.append(dict(mi=r['mi'],state=r['state'],P=r['P'],t=r['t'],y=r['y'],H=2*r['h']))
    return out
def method_path(c,ref,p,div,bits,mode,hor):
    P,t,y,H=c['P'],c['t'],c['y'],c['H'];h=H/div;d=P.d
    maxh=max(hor);refstates=[tuple(map(Q,x['y']))for x in ref['checkpoints']]
    floors=[Q(x['floor'])for x in ref['checkpoints']]
    expected=min(maxh,len(refstates));out=[];failure=None;stepno=0;sops=trans=0
    # Store the ideal coefficients once at the actual working precision;
    # bits=320 is the high-precision same-grid map control, not an MPFR format.
    try:
        with G.context(precision=bits):
            v=tuple(map(G.mpfr,y));hh=G.mpfr(h);z=G.mpfr(0);zy=(z,)*d
            if mode=='hermite':
                A,b,ix,cc=limit_table(p);A,b=cast((A,b),'raw',G.mpfr);cc=tuple(map(G.mpfr,cc))
            for checkpoint in range(1,expected+1):
                for j in range(div):
                    tt=G.mpfr(t+stepno*h)
                    if mode=='taylor':
                        inc,w=taylor_inc(P,tt,v,hh,p);sops+=w[0];trans+=w[1]
                    else:
                        K=[];tapes=[];ops=0
                        for i,row in enumerate(A):
                            bi,off,k=ix[i]
                            if not k:tapes.append(P.tape())
                            Y=v if not k else zy
                            if row:Y=tuple(x+hh*a for x,a in zip(Y,lin(row,K,d,z)));ops+=2*d*len(row)+2*d
                            stepcheck(Y);tc=(tt if not k else z)+hh*cc[i];ops+=2
                            val=tapes[bi].push(Y,tc);stepcheck(val);K.append(val)
                        inc=tuple(hh*x for x in lin(b,K,d,z));ops+=2*d*len(b)+d
                        sops+=ops+sum(T.ops for T in tapes);trans+=sum(T.trans for T in tapes)
                    v=tuple(x+a for x,a in zip(v,inc));stepcheck(v);sops+=d;stepno+=1
                qv=tuple(map(Q,v));rv=refstates[checkpoint-1]
                # Measure every precision at the same high-precision diagnostic,
                # rather than rounding the reported error norm in the method's precision.
                with G.context(precision=256):
                    den=norm(rv);err=norm(dif(qv,rv));ee=lg(err/den)if den else None
                    ff=lg(G.mpfr(floors[checkpoint-1])/den)if den else None
                # Keep a compact checkpoint log for peak and refinement diagnostics.
                out.append(dict(n=checkpoint,error=ee,absolute=lg(err),floor=ff,
                                resolved=ee is not None and ff is not None and ee>ff+4,
                                scalar=sops,primitive=trans))
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:failure=str(e)
    rows=[]
    for n in hor:
        if n>len(refstates):status='reference unavailable'
        elif n>len(out):status='method guard'
        else:status='ok'
        d0=dict(model=c['mi'],state=c['state'],p=p,div=div,bits=bits,mode=mode,horizon=n,
                 status=status,lastCheckpoint=len(out),stepsDone=stepno,guard=failure)
        if status=='ok':
            r=out[n-1];e=[x['error']for x in out[:n]if x['error']is not None]
            d0.update(endpoint=r['error'],peak=max(e)if e else None,absolute=r['absolute'],
                      floor=r['floor'],resolved=r['resolved'],scalar=r['scalar'],primitive=r['primitive'])
        rows.append(d0)
    return rows
def design(c):
    ans=[]
    # All 44 model-initial-state cases, broad fixed-step/precision study.
    for p in BASE_ORDERS:
     for div in (1,2):
      for bits in BASE_PREC:
       ans.append((p,div,bits,(8,32)))
    # Additional fine step at high precisions, to test observed convergence.
    for p in (8,12):
     for bits in (113,320):ans.append((p,4,bits,(8,32)))
    if c['mi'] in LONG_IDS and c['state']==0:
        # Existing broad paths already computed 8,32; extend independent trajectories
        # at coarse and medium steps to 128H, reporting only the additional horizon.
        for p in (8,12,16):
         for div in (1,2):
          for bits in (53,113,320):ans.append((p,div,bits,(128,)))
    return ans
def one(c):
    mi,st=c['mi'],c['state'];outp=HERE/f'case-{mi:02d}-{st}.json.gz'
    if outp.exists():z=gzread(outp);return mi,st,len(z['rows']),z['reference']['valid'],collections.Counter(r['status']for r in z['rows'])
    n=128 if mi in LONG_IDS and st==0 else 32
    ref=reference(c,n);rows=[]
    for p,div,bits,hor in design(c):
        for mode in ('hermite','taylor'):
            rows.extend(method_path(c,ref,p,div,bits,mode,hor))
    gzwrite(outp,dict(reference=ref,rows=rows))
    return mi,st,len(rows),ref['valid'],collections.Counter(r['status']for r in rows)
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int)
    args=pa.parse_args();cases=case_records()
    if args.ids:cases=[c for c in cases if c['mi'] in args.ids]
    # Each case persists independently, so a resumed run skips completed cases.
    if args.workers==1:
        for c in cases:print(*one(c),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            F=[ex.submit(one,c)for c in cases]
            for f in as_completed(F):print(*f.result(),flush=True)
    records=[];rows=[]
    for c in case_records():
        p=HERE/f"case-{c['mi']:02d}-{c['state']}.json.gz"
        if p.exists():
            v=gzread(p);records.append(v['reference']);rows.extend(v['rows'])
    gzwrite(HERE/'reference-trajectories.json.gz',records)
    gzwrite(HERE/'trajectory-cells.json.gz',rows)
    print('complete',len(records),'references',len(rows),'trajectory-horizon rows')
if __name__=='__main__':main()
