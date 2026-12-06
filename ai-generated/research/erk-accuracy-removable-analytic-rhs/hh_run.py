#!/usr/bin/env python3
"""Matched stable-vs-literal exprel evaluation, same classical ODE/tableaux."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import argparse,json,math,statistics,time,sys
import analytic_program as AP
import analytic_run as AR
import hh_model as HH
from analytic_program import G,Q,ctx,arb,cv,ub,ep
BITS=AR.BITS;HI=AR.HI;BASE=Path(__file__).resolve().parent
AP.field=HH.field;AP.Program=HH.Program

def primitive_sweep():
    ctx.prec=448;out=[]
    for q in BITS:
        U=Q(2)**(-q);bound=2*U/(1-U)
        for k in sorted({1,q//4,q//2,q-4,q-2,q-1,q,q+1,q+4,q+16}):
            for sign in (-1,1):
                x=sign*Q(2)**(-k);v=HH.reciprocal_exprel_ball(cv(x))
                with G.context(precision=q):
                    arg=G.mpfr(x);a=HH.reciprocal_exprel(arg,'stable')
                    try:b=HH.reciprocal_exprel(arg,'literal');fail=None
                    except ArithmeticError as e:b=None;fail=str(e)
                ea=ub((cv(Q(a))-v)/v);assert ea<=bound,(q,k,sign,float(ea),float(bound))
                eb=ub((cv(Q(b))-v)/v)if b is not None else None
                out.append(dict(bits=q,exponent=k,sign=sign,stableRelativeErrorUpper=float(ea),literalRelativeErrorUpper=float(eb)if eb is not None else None,
                                stableBound=float(bound),literalFailure=fail))
        with G.context(precision=q):
            assert HH.reciprocal_exprel(G.mpfr(0),'stable')==HH.reciprocal_exprel(G.mpfr(0),'literal')==1
            try:HH.reciprocal_exprel(G.mpfr(0),'unguarded')
            except ArithmeticError:pass
            else:raise AssertionError('unguarded removable point')
    return out

def gate_err(a,b):return AR.err(a[1:],b[1:])
def voltage_err(a,b):return AR.err(a[:1],b[:1])
def local_literal(m,T,refs,S,primary):
    P=HH.Program(m);L=HH.Program(m,'literal');H=Q(m['h']);R={(z['state'],z['div']):z for z in refs['local']}
    frozen={(r['method'],r['state'],r['div']):r for r in primary['observations']};out=[];fail=[];miss=0
    with G.context(precision=HI):
        for i,z in enumerate(m['states']):
            y=tuple(map(Q,z))
            for name,meta in S.items():
                ts={q:AR.qt(T[name]['rounded'][str(q)])for q in BITS}
                step={q:(AR.stepper(P,ts[q],HI),AR.stepper(P,ts[q],q),AR.stepper(L,ts[q],q))for q in BITS}
                for div in (1,2,4):
                    h=H/div;truth=tuple(map(Q,R[i,div]['endpoint']));delta=tuple(G.mpfr(v)-G.mpfr(w)for v,w in zip(truth,y));old=frozen.get((name,i,div))
                    if old is None:miss+=len(BITS);continue
                    for q in BITS:
                        if str(q)not in old['formats']or old['formats'][str(q)].get('arithmetic')is None:miss+=1;continue
                        yq=AR.qstate(y,q);assert yq==y;hi,st,li=step[q]
                        co,_,b0=hi(0,yq,h);ds,ys,bs=st(0,yq,h);assert not b0 and not bs
                        ea=AR.err(ds,co);assert ea==old['formats'][str(q)]['arithmetic']
                        try:
                            dl,yl,bl=li(0,yq,h)
                            if bl:raise ArithmeticError('stage/domain guard')
                            out.append(dict(method=name,state=i,div=div,bits=q,stableArithmetic=ea,literalArithmetic=AR.err(dl,co),
                               stableGateArithmetic=gate_err(ds,co),literalGateArithmetic=gate_err(dl,co),
                               stableVoltageArithmetic=voltage_err(ds,co),literalVoltageArithmetic=voltage_err(dl,co),
                               stableTotal=AR.err(ds,delta),literalTotal=AR.err(dl,delta),stableStoredTotal=AR.err(ys,truth),literalStoredTotal=AR.err(yl,truth),
                               rhsIncrementDifference=AR.err(ds,dl)))
                        except (ArithmeticError,AssertionError,ZeroDivisionError,ValueError)as e:fail.append([name,i,div,q,str(e)])
            print('literal local state',i,'records',len(out),'failures',len(fail),flush=True)
    return dict(observations=out,failures=fail,stableUnavailable=miss)

def global_literal(m,T,refs,S,primary):
    P=HH.Program(m);L=HH.Program(m,'literal');H=Q(m['h']);y=tuple(map(Q,m['states'][0]));truth=tuple(map(Q,refs['globalReference']['endpoint']))
    frozen={(r['method'],r['div']):r for r in primary['observations']};out=[];fail=[];miss=0
    with G.context(precision=HI):
        for name,meta in S.items():
            ts={q:AR.qt(T[name]['rounded'][str(q)])for q in BITS}
            step={q:(AR.stepper(P,ts[q],HI),AR.stepper(P,ts[q],q),AR.stepper(L,ts[q],q))for q in BITS}
            for div in (1,2):
                n=8*div;h=H/div;old=frozen.get((name,div))
                if old is None:miss+=len(BITS);continue
                for q in BITS:
                    if str(q)not in old['formats']:miss+=1;continue
                    hi,st,li=step[q];co,b0=AR.traj(hi,y,h,n);ys,bs=AR.traj(st,y,h,n);assert not b0 and not bs
                    ea=AR.err(ys,co);assert ea==old['formats'][str(q)]['arithmetic']
                    try:
                        yl,bl=AR.traj(li,y,h,n)
                        if bl:raise ArithmeticError('stage/domain guard')
                        out.append(dict(method=name,div=div,bits=q,stableArithmetic=ea,literalArithmetic=AR.err(yl,co),
                           stableGateArithmetic=gate_err(ys,co),literalGateArithmetic=gate_err(yl,co),
                           stableVoltageArithmetic=voltage_err(ys,co),literalVoltageArithmetic=voltage_err(yl,co),stableTotal=AR.err(ys,truth),literalTotal=AR.err(yl,truth),
                           rhsEndpointDifference=AR.err(ys,yl)))
                    except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:fail.append([name,div,q,str(e)])
    return dict(observations=out,failures=fail,stableUnavailable=miss)

def stats(a):
    if not a:return None
    a=sorted(a);return dict(n=len(a),min=a[0],median=statistics.median(a),max=a[-1],fractionLiteralWorse=sum(v>1 for v in a)/len(a))
def sign(x):return (x>0)-(x<0)
def summarize_literal(L,S,local):
    rows=L['observations'];groups=defaultdict(list)
    for r in rows:groups[r.get('state',0),r['bits']].append(r)
    out={}
    metrics=['Arithmetic','GateArithmetic','VoltageArithmetic','Total']+(['StoredTotal']if local else [])
    for (i,q),rs in groups.items():
        out[f'{i}/{q}']={k:stats([r['literal'+k]/r['stable'+k]for r in rs if r['stable'+k]>0])for k in metrics}
        out[f'{i}/{q}']['differentFraction']=sum(r['rhsIncrementDifference'if local else 'rhsEndpointDifference']>0 for r in rs)/len(rs)
    ranks={}
    for p in sorted({v['order']for v in S.values()}):
        by=defaultdict(list);cases=defaultdict(list)
        for r in rows:
            if S[r['method']]['order']==p:cases[r.get('state',0),r['div'],r['bits']].append(r)
        for rs in cases.values():
            for a,b in combinations(rs,2):
                f,g=S[a['method']]['family'],S[b['method']]['family']
                if f==g:continue
                x=sign(a['stableArithmetic']-b['stableArithmetic']);y=sign(a['literalArithmetic']-b['literalArithmetic'])
                if x and y:by[tuple(sorted((f,g)))].append(float(x==y))
        ranks[str(p)]=statistics.mean(statistics.mean(v)for v in by.values())if by else None
    return dict(records=len(rows),failures=L['failures'],stableUnavailable=L['stableUnavailable'],byStatePrecision=out,arithmeticRankConcordance=ranks,rawSHA256=AR.digest(L))

def main():
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');args=a.parse_args()
    source=args.source.resolve()/'erk-accuracy-memory-electrodiffusion-holdout';S={m['id']:m for m in AP.read(source/'methods.json')};T={m['id']:m for m in AP.read(source/'format-tables.json.gz')}
    m=HH.model();cal=HH.calibration();pp=primitive_sweep();r=AP.refs_one(m)
    refReceipt=dict(calibration=cal,primitiveSweeps=len(pp),referenceSHA256=AR.digest(r),modelSHA256=AR.digest(m),
      maxLocalRadius=max(float(Q(z['radiusUpper']))for z in r['local']),globalRadius=float(Q(r['globalReference']['radiusUpper'])),
      localEndpoints=len(r['local']),localSegments=r['localSegments'],globalSegments=len(r['globalReference']['certificates']),maxDOP853=r['maxDOP853RMS'])
    print('REFERENCE_RECEIPT',json.dumps(refReceipt,separators=(',',':')),flush=True)
    P=HH.Program(m);L=AR.local_one(P,m,T,r,S);G0=AR.global_one(P,m,T,r,S);summary=AR.analyze([L],[G0],S,T,source)
    print('PRIMARY_FAIL',json.dumps([L['failures'],L.get('oracleFailures',[]),G0['failures']],separators=(',',':')),flush=True)
    print('PRIMARY_RESULT',json.dumps(AR.compact(summary),separators=(',',':'),allow_nan=False),flush=True)
    ll=local_literal(m,T,r,S,L);gg=global_literal(m,T,r,S,G0);lit=dict(local=summarize_literal(ll,S,True),global_=summarize_literal(gg,S,False),primitive=pp)
    print('LITERAL',json.dumps(lit,separators=(',',':'),allow_nan=False),flush=True)
    if args.write:
        AP.dump(BASE/'catalog.json',m);AP.dump(BASE/'references.json.gz',r);AP.dump(BASE/'reference-receipt.json',refReceipt)
        AP.dump(BASE/'local-observations.json.gz',[L]);AP.dump(BASE/'global-observations.json.gz',[G0]);AP.dump(BASE/'summary.json.gz',summary)
        AP.dump(BASE/'literal-local.json.gz',ll);AP.dump(BASE/'literal-global.json.gz',gg);AP.dump(BASE/'literal-summary.json',lit)
if __name__=='__main__':main()
