#!/usr/bin/env python3
"""Reuse the frozen holdout references; test all rational integer split choices."""
from pathlib import Path
import sys,json,gzip,argparse,collections
from concurrent.futures import ProcessPoolExecutor,as_completed
from functools import cache
HERE=Path(__file__).resolve().parent
SP=HERE.parent/'erk-near-order-hermite-weighted-mean-splits'
if not SP.exists():SP=HERE.parent/'hermite-parametric-profiles'
sys.path.insert(0,str(SP))
from factorization import (spec,one_sparse,sparse,terminal_fast,jacobian_jet,inverse_jet,mvm,
                           Q,G,norm,dif,lg,lin,cast,stepcheck,vscale,vadd,AnalyticProgram,true_coeff,HOLD)
from holdout import S,verify_domain,statrow,table as prior_table
from contraction import principal,DomainGuard
from core import gzwrite,gzread
ORDERS=(6,8,12,16)
REF=gzread(HOLD/'holdout-cells.json.gz')

@cache
def table(p,mode):
    if mode=='half-d':
        r=(p-2)//2;return sparse(p,(Q(r+1,p+1),Q(1,2)))
    q=int(mode.split('-')[-1]);s,a,ec=spec(p,q);return one_sparse(p,q,a)
def modes(p):return tuple(f'head-{q}'for q in range(p//2,p))+('half-d',)

def predictions(P,sp,t,y,p,bits):
    with G.context(precision=bits):
        t=G.mpfr(t);y=tuple(map(G.mpfr,y));verify_domain(sp,t,y)
        ys=true_coeff(P,t,y,p+1);smax=p-p//2-1
        V=inverse_jet(jacobian_jet(P,t,ys,smax));out={}
        for mode in modes(p):
            if mode=='half-d':
                r=(p-2)//2;z=principal(P,t,y,p,terminal_fast(p,(Q(r+1,p+1),Q(1,2))),ys)
            else:
                q=int(mode.split('-')[-1]);s,a,ec=spec(p,q)
                z=vscale(mvm(V[s+1],ys[q+1]),G.mpfr(-Q(s+1,p+1)*ec))
            out[mode]=tuple(map(Q,z))
        return out

def increment(P,sp,t,y,h,p,mode,bits):
    try:
        with G.context(precision=bits):
            t=G.mpfr(t);y=tuple(map(G.mpfr,y));h=G.mpfr(h);z=G.mpfr(0);zero=(z,)*P.d
            A,b,ix,cc=table(p,mode);A,b=cast((A,b),'raw',G.mpfr);cc=tuple(map(G.mpfr,cc));K=[];T=[]
            verify_domain(sp,t,y)
            for i,row in enumerate(A):
                bi,o,j=ix[i]
                if not j:T.append(P.tape())
                v=y if not j else zero
                if row:v=tuple(x+h*w for x,w in zip(v,lin(row,K,P.d,z)))
                tc=(t if not j else z)+h*cc[i]
                if not j:verify_domain(sp,tc,v)
                K.append(T[bi].push(v,tc));stepcheck(K[-1])
            out=tuple(h*v for v in lin(b,K,P.d,z))
            verify_domain(sp,t+h,vadd(y,out));stepcheck(out)
            return tuple(map(Q,out)),None
    except (DomainGuard,ArithmeticError,ValueError)as e:return None,str(e)

def jet_work(P,r):
    # Count actual algebraic operations in the independent JetStream code:
    # sum(generator,0) adds each term, even the first. Exclude guard checks,
    # memory traffic, casts, constant loads other than the explicit zero+const.
    scalar=primitive=0
    for k in range(r):
        for op,*ix in P.ops[P.d+1:]:
            if op=='const':scalar+=not k
            elif op=='cos-of':pass
            elif op in ('neg','add','sub'):scalar+=1
            elif op in ('mul','div'):scalar+=2*k+2
            elif not k:primitive+=1
            elif op in ('exp','log'):scalar+=3*k+1
            elif op=='sqrt':scalar+=2*k+1
            elif op=='sincos':scalar+=6*k+3
            else:raise ValueError(op)
    return scalar,primitive
def work(P,p,mode):
    d=P.d
    if mode=='taylor':
        a,b=jet_work(P,p);return (a+3*p*d,b)
    tab=prior_table(p,mode)if mode in ('original','centered')else table(p,mode)
    A,b,ix,c=tab
    a=2*d*sum(len(row)for row in A)+2*d*sum(bool(row)for row in A)+2*p+2*d*len(b)+d
    primitive=0
    for m in collections.Counter(bi for bi,o,j in ix).values():
        x,y=jet_work(P,m);a+=x;primitive+=y
    return (a,primitive)

def run_case(i,fresh=False):
    cp=HERE/f'case-{i:02d}.json.gz'
    if cp.exists()and not fresh:return i,len(gzread(cp)['rows'])
    r=REF[i];sp=S[i];assert r['id']==sp['id']
    P=AnalyticProgram(sp);rows=[];allwork={}
    refs={(x['state'],x['div']):x for x in r['references']}
    for p in ORDERS:
        allwork[str(p)]={m:work(P,p,m)for m in (*modes(p),'original','centered','taylor')}
        for state in (0,1):
            r0=refs[state,2];t=Q(r0['t']);y=tuple(map(Q,r0['y']))
            a=predictions(P,sp,t,y,p,448);b=predictions(P,sp,t,y,p,576)
            with G.context(precision=256):
                cf={m:Q(64*norm(dif(a[m],b[m]))+(1+norm(b[m]))*G.mpfr(2)**-520)for m in modes(p)}
            for div,bits in ((2,53),(2,113),(2,576),(512,576)):
                z=refs[state,div];h=Q(z['h']);floor=Q(z['floor']);truth=dif(tuple(map(Q,z['endpoint'])),y);den=norm(truth)
                for m in modes(p):
                    v,guard=increment(P,sp,t,y,h,p,m,bits)
                    x=dict(state=state,p=p,div=div,bits=bits,mode=m,guard=guard)
                    if v is not None:x.update(statrow(v,truth,b[m],h,p,floor,den,cf[m],bits))
                    rows.append(x)
    data=dict(index=i,id=r['id'],domain=r['domain'],source=r['source'],affineControl=r['affineControl'],work=allwork,rows=rows)
    if fresh:return data
    gzwrite(cp,data);return i,len(rows)
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',type=int,nargs='*');a=pa.parse_args()
    ids=a.ids or list(range(len(REF)))
    for p in ORDERS:
        for m in modes(p):table(p,m)
    if a.workers==1:
        for i in ids:print(*run_case(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            for f in as_completed([ex.submit(run_case,i)for i in ids]):print(*f.result(),flush=True)
    out=[gzread(HERE/f'case-{i:02d}.json.gz')for i in range(len(REF))if (HERE/f'case-{i:02d}.json.gz').exists()]
    gzwrite(HERE/'split-cells.json.gz',out);print('complete',len(out),sum(len(x['rows'])for x in out))
if __name__=='__main__':main()
