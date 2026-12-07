#!/usr/bin/env python3
"""Replay source-traced finite ODE models on the frozen 52-tableau inventory."""
from pathlib import Path
import json,sys,hashlib,argparse,statistics
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk-accuracy-analytic-nonpolynomial-holdout'))
sys.path.insert(0,str(ROOT/'erk-accuracy-diffusion-kinetic-game-holdout'))
import analytic_program as AP
import analytic_run as AR
import diffusion_kinetic_game_run as O
import geometry_thermal_models as M
O.M=M;AP.field=M.field;AP.Program=O.Program
def linear_invariants(key,y):
    v=M.invariants(key,y)
    return v[:1] if key=='graph-wasserstein-hamiltonian' else v
O.linear_invariants=linear_invariants
from analytic_program import Q,cv,ctx,ub

def refchecks(cat,R):
    ctx.prec=448;out=O.references_check(cat,R);receipt=[]
    for m in cat:
        key=m['id'];rows=R[key]['local']+[dict(R[key]['globalReference'],state=0)]
        for r in rows:
            v=tuple(map(cv,map(Q,m['states'][r['state']])));z=O.refbox(r)
            if key in ('perona-malik-periodic','caginalp-enthalpy'):
                assert M.observable(key,v)>M.observable(key,z),(key,'energy decrease')
                receipt.append([key,r['state'],r.get('div',0),'energy decrease',float(ub(M.observable(key,v)-M.observable(key,z)))])
            if key=='perona-malik-periodic':
                assert sum(a*a for a in v)>sum(a*a for a in z)
            if key=='stefan-conservative-fv':
                assert z[M.NS]>v[M.NS] and z[M.NS+1]>v[M.NS+1]
                receipt.append([key,r['state'],r.get('div',0),'front and incoming heat increase',float(ub(z[M.NS]-v[M.NS]))])
    return dict(invariants=out,strictEnergyOrFrontChecks=receipt)
def highlights(summary):
    # Compact, source-reproducible no-fit comparisons; retain support counts.
    p={}
    for k in ('local-truncation','global-truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic','global-arithmetic'):
        if k not in summary:continue
        p[k]=[]
        for z in summary[k]:
            p[k].append(dict(order=z['order'],familyPairs=z['familyPairs'],scores={a:[v[x]for x in ('skill','rank','magnitudeCoverage','rankCoverage')] for a,v in z['scores'].items()}))
    return dict(scores=p,coverage=summary['coverage'],dominance=summary['dominance'],
                rhsRoundOnceRankConcordance=summary['rhsRoundOnceRankConcordance'],
                rhsNativeToOnceRoundedMedianRatio=summary['rhsNativeToOnceRoundedMedianRatio'],
                rhsExpressionDifferenceFraction=summary['rhsExpressionDifferenceFraction'])

def exact_guard_trace(P,T,y,h):
    ctx.prec=448;A,b=T;Y=tuple(map(cv,y));ks=[];bad=[]
    def comb(row):
        return tuple(cv(h)*sum((a*k[i] for a,k in zip(row,ks) if not a.is_zero()),AP.arb(0)) for i in range(P.d))
    def check(i,u):
        for label,c,terms in P.guards:
            v=cv(c)+sum((cv(a)*u[j] for j,a in terms),AP.arb(0))
            if not v>0:bad.append(dict(stage=i,guard=label,lo=str(AP.ep(v.lower())),hi=str(AP.ep(v.upper())),negative=bool(v<0)))
    for i,row in enumerate(A,1):
        u=tuple(a+b for a,b in zip(Y,comb(row)));check(i,u);ks.append(P.ball(cv(h)*sum(row,AP.arb(0)),u))
    check('output',tuple(a+b for a,b in zip(Y,comb(b))))
    return bad

def native_guard_trace(P,T,y,h,q):
    A,b=AR.qt(T)
    with AP.G.context(precision=q):
        F=AP.G.mpfr;zero=F(0);h=F(h);Y=tuple(map(F,y));ks=[];bad=[];f=P.evaluator(F)
        a=tuple(tuple((j,F(v)) for j,v in enumerate(r) if v) for r in A);w=tuple((j,F(v)) for j,v in enumerate(b) if v)
        def comb(row):
            z=[zero]*P.d
            for j,v in row:z=[x+v*u for x,u in zip(z,ks[j])]
            return tuple(h*x for x in z)
        def check(i,u):
            x=tuple(map(Q,u))
            for label,c,terms in P.guards:
                v=c+sum(a*x[j] for j,a in terms)
                if v<=0:bad.append(dict(stage=i,guard=label,value=str(v)))
        for i,row in enumerate(a,1):
            u=tuple(x+z for x,z in zip(Y,comb(row))) if row else Y
            check(i,u);ks.append(f(h*sum((v for _,v in row),zero),u))
        check('output',tuple(x+z for x,z in zip(Y,comb(w))))
    return bad

def diagnose(cat,local,T):
    M0={m['id']:m for m in cat};out=[]
    for block in local:
        m=M0[block['id']];P=O.Program(m)
        for method,state,div,q,msg in block['failures']:
            if q=='intended' or msg!='stage/domain guard':continue
            q=int(q);y=tuple(map(Q,m['states'][state]));h=Q(m['h'])/div;t=T[method]
            a=exact_guard_trace(P,AR.bt(t['intervals']),y,h)
            b=exact_guard_trace(P,AR.bt(t['rounded'][str(q)]),y,h)
            c=native_guard_trace(P,t['rounded'][str(q)],y,h,q)
            assert not a and (b or c)
            out.append(dict(model=block['id'],method=method,state=state,div=div,q=q,intended=a,storedExact=b,native=c))
    return out

ALIAS='HeHuangQD4';REP='Classical RK4'
def alias_check(S,T,blocks):
    assert T[ALIAS]['intervals']==T[REP]['intervals'] and T[ALIAS]['rounded']==T[REP]['rounded']
    assert S[ALIAS]['order']==S[REP]['order']==4
    counts={}
    for label,data in blocks.items():
        n=0
        for b in data:
            for key in ('observations','massRows'):
                if key not in b:continue
                def plain(method):return [{k:v for k,v in r.items() if k!='method'} for r in b[key] if r['method']==method]
                a,c=plain(ALIAS),plain(REP);assert a==c,(b['id'],label,key,'alias')
                n+=len(a)
        counts[label]=n
    return counts

def filtered(data,cat):
    dim={m['id']:m['dimension'] for m in cat};out=[]
    for b in data:
        r={**b}
        for k in ('observations','massRows'):
            if k in r:r[k]=[z for z in b[k] if z['method']!=ALIAS]
        for k in ('failures','oracleFailures'):
            if k in r:r[k]=[z for z in b[k] if z[0]!=ALIAS]
        if 'signedLowerComponentsChecked' in r:r['signedLowerComponentsChecked']-=4*dim[b['id']]*3
        if 'observableLowerChecks' in r:r['observableLowerChecks']-=5*3
        if 'linearInvariantIntervalChecks' in r:
            # Every included alias state/mesh/format has one affine invariant.
            old=[z for z in b.get('observations',[]) if z['method']==ALIAS]
            r['linearInvariantIntervalChecks']-=sum(1+len(z['formats']) for z in old)
        out.append(r)
    return out
def counts(data):
    return dict(records=sum(len(b['observations']) for b in data),formats=sum(len(r['formats']) for b in data for r in b['observations']),
      failures=sum(len(b.get('failures',[])) for b in data),oracleFailures=sum(len(b.get('oracleFailures',[])) for b in data),
      signedLowerComponents=sum(b.get('signedLowerComponentsChecked',0) for b in data),hash=AR.digest(data))
def main():
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,default=ROOT);a.add_argument('--ids',nargs='*');a.add_argument('--reference-only',action='store_true');args=a.parse_args()
    root=args.source.resolve();source=root/'erk-accuracy-memory-electrodiffusion-holdout'
    S={m['id']:m for m in AP.read(source/'methods.json')};T={m['id']:m for m in AP.read(source/'format-tables.json.gz')}
    assert len(S)==52 and set(S)==set(T)
    cat=[m for m in M.generate() if not args.ids or m['id'] in args.ids]
    checks=M.checks();refs=[]
    for m in cat:
        z=AP.refs_one(m);refs.append(z)
        print('REFERENCE',m['id'],z['localSegments'],len(z['globalReference']['certificates']),float(Q(z['globalReference']['radiusUpper'])),flush=True)
    R={r['id']:r for r in refs};receipt=dict(modelChecks=checks,catalogSHA256=AR.digest(cat),referenceSHA256=AR.digest(refs),
        referenceChecks=refchecks(cat,R),coverage=[dict(id=r['id'],localEndpoints=len(r['local']),localSegments=r['localSegments'],globalSegments=len(r['globalReference']['certificates']),
            maxLocalRadius=max(float(Q(x['radiusUpper'])) for x in r['local']),globalRadius=float(Q(r['globalReference']['radiusUpper'])),maxDOP853=r['maxDOP853RMS']) for r in refs])
    print('REFERENCE_RECEIPT',json.dumps(receipt,separators=(',',':'),allow_nan=False),flush=True)
    if args.reference_only:return
    local=[];glob=[];lo=[];go=[]
    for m in cat:
        P=O.Program(m);r=R[P.key];l=AR.local_one(P,m,T,r,S);g=AR.global_one(P,m,T,r,S);local.append(l);glob.append(g)
        lo.append(O.local_obs(P,m,T,r,S,l));go.append(O.global_obs(P,m,T,r,S,g))
        print('OBSERVABLE_DONE',P.key,len(lo[-1]['observations']),len(go[-1]['observations']),flush=True)
    new={m['id'] for m in cat if m['primary']}
    pick=lambda d,primary:[r for r in d if (r['id'] in new)==primary]
    aliases=alias_check(S,T,dict(local=local,global_=glob,observableLocal=lo,observableGlobal=go))
    diagnostics=diagnose(cat,local,T)
    execution=dict(primaryLocal=counts(pick(local,True)),primaryGlobal=counts(pick(glob,True)),relatedLocal=counts(pick(local,False)),relatedGlobal=counts(pick(glob,False)),allLocal=counts(local),allGlobal=counts(glob),exactAlias=dict(alias=ALIAS,representative=REP,checks=aliases))
    print('PRIMARY_FAILURES',json.dumps([[b['id'],b['failures'],b.get('oracleFailures',[])] for b in local+glob],separators=(',',':')),flush=True)
    print('GUARD_DIAGNOSTIC',json.dumps(diagnostics,separators=(',',':')),flush=True)
    S1={k:v for k,v in S.items() if k!=ALIAS};T1={k:v for k,v in T.items() if k!=ALIAS};L1,G1=filtered(local,cat),filtered(glob,cat)
    P=highlights(AR.analyze(pick(L1,True),pick(G1,True),S1,T1,source)) if new else None
    nested=highlights(AR.analyze(pick(L1,False),pick(G1,False),S1,T1,source)) if any(not m['primary'] for m in cat) else None
    print('PRIMARY',json.dumps(dict(primary=P,relatedDiscretization=nested,execution=execution,scoringTableauCount=len(S1)),separators=(',',':'),allow_nan=False),flush=True)
    obs=O.compact_observable(filtered(lo,cat),filtered(go,cat),S1,source)
    print('OBSERVABLE',json.dumps(obs,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
