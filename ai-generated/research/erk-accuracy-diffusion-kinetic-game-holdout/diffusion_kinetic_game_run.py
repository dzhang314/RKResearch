#!/usr/bin/env python3
"""Three new finite ODE mechanisms and exact state/observable error comparisons."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import argparse,json,math,statistics,time,sys,importlib.util
import analytic_program as AP
import analytic_run as AR
import diffusion_kinetic_game_models as M
from analytic_program import G,Q,ctx,arb,arb_series,cv,ep,ub,fc
BITS=AR.BITS;HI=AR.HI;BASE=Path(__file__).resolve().parent
AP.field=M.field
class Program(AP.Program):
    def oracle(self,q,t,y):
        z=M.field(self.key,Q(t),tuple(map(Q,y)),AP.Ops(Q,None,None,None,None))
        with G.context(precision=q):return tuple(G.mpfr(v)for v in z)
AP.Program=Program

def refbox(r):
    rad=Q(r['radiusUpper']);return tuple(AP.box(Q(v)-rad,Q(v)+rad)for v in r['endpoint'])
def linear_invariants(key,y):
    v=M.invariants(key,y);return v[:2]if key=='bilinear-game-replicator'else v
def references_check(catalog,R):
    ctx.prec=448;out=[]
    for m in catalog:
        r=R[m['id']]
        for x in r['local']+[dict(r['globalReference'],state=0)]:
            y=tuple(map(Q,m['states'][x['state']]));z=M.invariants(m['id'],refbox(x));v=M.invariants(m['id'],y)
            assert all(a.contains(cv(b))for a,b in zip(z,v)),(m['id'],x['state'],x.get('div',0),'invariant')
            out.append(dict(id=m['id'],state=x['state'],div=x.get('div',0),invariants=len(z),maxDiscrepancy=float(max(ub(a-cv(b))for a,b in zip(z,v)))))
    return out

def abs_bounds(z):
    a=abs(z);return max(Q(0),ep(a.lower())),ub(a)
def squared_rms_bounds(x,y):
    lo,hi=zip(*(abs_bounds(a-b)for a,b in zip(x,y)))
    return sum(a*a for a in lo)/len(x),sum(a*a for a in hi)/len(x)
def pack(a):return list(map(str,a))
def signal(z):
    a,b=abs_bounds(z)
    return float((a+b)/2)if a>0 else None
def observable_jet(P,T,y,p,truthSeries):
    N=p+2;ctx.cap=N+1;Y=tuple(arb_series([cv(v)],prec=N+1)for v in y);h=arb_series([0,1],prec=N+1)
    dr=AR.ball_step(P,T,Y,h,arb(0));yr=tuple(a+b for a,b in zip(Y,dr))
    yt=tuple(arb_series(list(a[:N+1]),prec=N+1)for a in truthSeries)
    w=M.observable(P.key,yr)-M.observable(P.key,yt)
    assert all(fc(w,k).contains(0)for k in range(p+1)),(P.key,p,'observable order')
    return fc(w,p+1),fc(w,p+2),p+1
def local_obs(P,m,T,R,S,primary):
    ctx.prec=448;H=Q(m['h']);refs={(r['state'],r['div']):r for r in R['local']};out=[];checks=0;invariantChecks=0;massRows=[]
    frozen={(r['method'],r['state'],r['div']):r for r in primary['observations']};observable=P.key!='finite-kinetic-poisson'
    with G.context(precision=HI):
        for i,z in enumerate(m['states']):
            y=tuple(map(Q,z));Y=tuple(map(cv,y));li=linear_invariants(P.key,y)
            tj=P.true_series(0,y,1,14)if observable else None
            for k,meta in S.items():
                p=meta['order'];table=T[k];exact=AR.bt(table['intervals'])
                Bs={q:AR.bt(table['rounded'][str(q)])for q in BITS};steps={q:AR.stepper(P,AR.qt(table['rounded'][str(q)]),q)for q in BITS}
                if observable:a,b,n=observable_jet(P,exact,y,p,tj);checks+=n
                for div in (1,2,4):
                    old=frozen.get((k,i,div))
                    if old is None:continue
                    h=H/div;ref=refbox(refs[i,div]);Z=AR.ball_step(P,exact,Y,cv(h),arb(0));hi=tuple(a+b for a,b in zip(Y,Z))
                    assert all(a.contains(cv(b))for a,b in zip(linear_invariants(P.key,hi),li));invariantChecks+=len(li)
                    if observable:
                        g0=cv(M.observable(P.key,y)) if P.key=='bilinear-game-replicator'else M.observable(P.key,ref)
                        gh=M.observable(P.key,hi);w=gh-g0;h0=cv(h)
                        r=dict(method=k,state=i,div=div,truncation=signal(w),principal=signal(h0**(p+1)*a),
                             twoGrade=signal(h0**(p+1)*(a+h0*b)),formats={},pairs={'truncation/intended':[pack(squared_rms_bounds(hi,ref)),pack(abs_bounds(w))]})
                    for q in BITS:
                        f=old['formats'].get(str(q))
                        if f is None:continue
                        Z=AR.ball_step(P,Bs[q],Y,cv(h),arb(0));co=tuple(a+b for a,b in zip(Y,Z))
                        assert all(a.contains(cv(b))for a,b in zip(linear_invariants(P.key,co),li));invariantChecks+=len(li)
                        _,lo,bad=steps[q](0,y,h);assert not bad;L=tuple(map(cv,map(Q,lo)))
                        md=[abs(a-b)for a,b in zip(linear_invariants(P.key,tuple(map(Q,lo))),li)]
                        massRows.append(dict(method=k,state=i,div=div,bits=q,maxLinearInvariantDrift=float(max(md))))
                        if not observable:continue
                        gc=M.observable(P.key,co);gl=M.observable(P.key,L)
                        for a0,b0,w0,kn in [(co,hi,gc-gh,'coefficient'),(L,co,gl-gc,'storedArithmetic'),(L,ref,gl-g0,'storedTotal')]:
                            sb=squared_rms_bounds(a0,b0);ob=abs_bounds(w0)
                            r['pairs'][kn+'/'+str(q)]=[pack(sb),pack(ob)];r['formats'].setdefault(str(q),{})[kn]=signal(w0)
                    if observable:out.append(r)
    return dict(id=P.key,observations=out,observableLowerChecks=checks,linearInvariantIntervalChecks=invariantChecks,massRows=massRows)

def global_obs(P,m,T,R,S,primary):
    ctx.prec=448;H=Q(m['h']);y=tuple(map(Q,m['states'][0]));li=linear_invariants(P.key,y);ref=refbox(R['globalReference']);out=[];invariantChecks=0;massRows=[]
    frozen={(r['method'],r['div']):r for r in primary['observations']};observable=P.key!='finite-kinetic-poisson'
    if observable:g0=cv(M.observable(P.key,y)) if P.key=='bilinear-game-replicator' else M.observable(P.key,ref)
    with G.context(precision=HI):
        for k,meta in S.items():
            table=T[k];exact=AR.bt(table['intervals']);Bs={q:AR.bt(table['rounded'][str(q)])for q in BITS};steps={q:AR.stepper(P,AR.qt(table['rounded'][str(q)]),q)for q in BITS}
            for div in (1,2):
                old=frozen.get((k,div))
                if old is None:continue
                h=H/div;n=8*div;hi=AR.ball_traj(P,exact,y,h,n)
                assert all(a.contains(cv(b))for a,b in zip(linear_invariants(P.key,hi),li));invariantChecks+=len(li)
                if observable:
                    gh=M.observable(P.key,hi);w=gh-g0
                    r=dict(method=k,div=div,truncation=signal(w),formats={},pairs={'truncation/intended':[pack(squared_rms_bounds(hi,ref)),pack(abs_bounds(w))]})
                for q in BITS:
                    f=old['formats'].get(str(q))
                    if f is None:continue
                    co=AR.ball_traj(P,Bs[q],y,h,n);assert all(a.contains(cv(b))for a,b in zip(linear_invariants(P.key,co),li));invariantChecks+=len(li)
                    lo,bad=AR.traj(steps[q],AR.qstate(y,q),h,n);assert not bad;L=tuple(map(cv,map(Q,lo)))
                    md=[abs(a-b)for a,b in zip(linear_invariants(P.key,tuple(map(Q,lo))),li)]
                    massRows.append(dict(method=k,div=div,bits=q,maxLinearInvariantDrift=float(max(md))))
                    if not observable:continue
                    gc=M.observable(P.key,co);gl=M.observable(P.key,L)
                    for a0,b0,w0,kn in [(co,hi,gc-gh,'coefficient'),(L,co,gl-gc,'storedArithmetic'),(L,ref,gl-g0,'storedTotal')]:
                        r['pairs'][kn+'/'+str(q)]=[pack(squared_rms_bounds(a0,b0)),pack(abs_bounds(w0))];r['formats'].setdefault(str(q),{})[kn]=signal(w0)
                if observable:out.append(r)
    return dict(id=P.key,observations=out,linearInvariantIntervalChecks=invariantChecks,massRows=massRows)

def compare_observable(block,S):
    # Every interval comparison below is exact rational; no tolerance ranking.
    rows=defaultdict(list);counts=defaultdict(Counter);family=defaultdict(lambda:defaultdict(list));best={};best2={}
    for r in block['observations']:
        name=r['method'];p=S[name]['order'];f=S[name]['family'];i=r.get('state',0);d=r['div']
        for k,(state,obs)in r['pairs'].items():rows[p,k,i,d].append((name,f,tuple(map(Q,state)),tuple(Q(x)**2 for x in obs)))
    for (p,k,i,d),v in rows.items():
        c=counts[str(p)+'/'+k]
        for (a,f,s,t),(b,g,u,w)in combinations(v,2):
            if f==g:continue
            c['comparisons']+=1
            sx=-1 if s[1]<u[0] else 1 if u[1]<s[0] else 0
            tx=-1 if t[1]<w[0] else 1 if w[1]<t[0] else 0
            if sx==0 or tx==0:c['unresolved']+=1;continue
            c['resolved']+=1;ok=sx==tx;c['concordant']+=int(ok);family[str(p)+'/'+k][tuple(sorted((f,g)))].append(float(ok))
            if ok:continue
            if sx>0:a,b=b,a;s,u=u,s;t,w=w,t
            if s[1]<=0 or w[1]<=0:continue
            r2=min(u[0]/s[1],t[0]/w[1]);assert r2>1
            if k not in best2 or r2>best2[k]:
                best2[k]=r2
                def rr(x):return [math.sqrt(float(v))for v in x]
                best[k]=dict(order=p,state=i,div=d,stateWinner=a,observableWinner=b,ratioLowerTimes1000=int(G.isqrt(G.mpz(G.floor(r2*10**6)))),
                    stateRMS=[rr(s),rr(u)],observableAbsError=[rr(t),rr(w)])
    summary={k:dict(v,rankConcordance=statistics.mean(statistics.mean(z)for z in family[k].values())if family[k]else None)for k,v in sorted(counts.items())}
    mass=defaultdict(list)
    for r in block['massRows']:mass[str(r['bits'])].append(r['maxLinearInvariantDrift'])
    return dict(id=block['id'],records=len(block['observations']),formats=sum(len(r['formats'])for r in block['observations']),
        lowerObservableChecks=block.get('observableLowerChecks',0),linearInvariantIntervalChecks=block['linearInvariantIntervalChecks'],
        massDriftByPrecision={k:dict(n=len(v),median=statistics.median(v),max=max(v),exactZeros=sum(x==0 for x in v))for k,v in sorted(mass.items())},
        comparisons=summary,strongestReversal=best,rawSHA256=AR.digest(block))

def observable_skill(blocks,S,source):
    sys.path.append(str(source));spec=importlib.util.spec_from_file_location('prior_analysis',source/'analyze.py');A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    v=[dict(id=b['id'],observations=[r for r in b['observations']if r['truncation']is not None])for b in blocks if b['observations']]
    result={}
    for b in v:
        result[b['id']]=[[p,dict((k,[z['skill'],z['rank'],z['magnitudeCoverage'],z['rankCoverage']])for k,z in A.compare('local-truncation',[b],S,p)['scores'].items())]for p in sorted({m['order']for m in S.values()})]
    return result

def compact_observable(local,glob,S,source):
    assert all(m['stages']==4 for m in S.values()if m['order']==4)
    def block(B):
        z=compare_observable(B,S);v=defaultdict(Counter);rank=defaultdict(list);best={}
        z['sameStabilityPolynomialOrderFour']={k.split('/',1)[1]:r for k,r in z['comparisons'].items()if k.startswith('4/')}
        for k,r in z['comparisons'].items():
            _,a=k.split('/',1);v[a].update({x:n for x,n in r.items()if x!='rankConcordance'})
            if r['rankConcordance']is not None:rank[a].append(r['rankConcordance'])
        for k,r in z['strongestReversal'].items():
            a,q=k.split('/')
            if a not in best or r['ratioLowerTimes1000']>best[a]['ratioLowerTimes1000']:best[a]=dict(r,precision=q)
        z['comparisons']={k:dict(r,orderRankRange=[min(rank[k]),max(rank[k])]if rank[k]else None)for k,r in sorted(v.items())}
        z['strongestReversal']=best;return z
    return dict(local=[block(x)for x in local],global_=[block(x)for x in glob],signedObservableSkill=observable_skill(local,S,source))

def main():
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');o=a.parse_args()
    source=o.source.resolve()/'erk-accuracy-memory-electrodiffusion-holdout';S={m['id']:m for m in AP.read(source/'methods.json')};T={m['id']:m for m in AP.read(source/'format-tables.json.gz')}
    catalog=M.generate();refs=[]
    for m in catalog:
        t=time.monotonic();r=AP.refs_one(m);refs.append(r)
        print('REFERENCE',m['id'],max(float(Q(x['radiusUpper']))for x in r['local']),float(Q(r['globalReference']['radiusUpper'])),r['localSegments'],len(r['globalReference']['certificates']),round(time.monotonic()-t,2),flush=True)
    R={r['id']:r for r in refs};receipt=dict(checks=M.checks(),referenceInvariantChecks=references_check(catalog,R),catalogSHA256=AR.digest(catalog),referenceSHA256=AR.digest(refs),
         coverage=[dict(id=r['id'],localEndpoints=len(r['local']),localSegments=r['localSegments'],globalSegments=len(r['globalReference']['certificates']),
                  maxLocalRadius=max(float(Q(x['radiusUpper']))for x in r['local']),globalRadius=float(Q(r['globalReference']['radiusUpper'])),maxDOP853=r['maxDOP853RMS'])for r in refs])
    print('REFERENCE_RECEIPT',json.dumps(receipt,separators=(',',':'),allow_nan=False),flush=True)
    local=[];glob=[];lo=[];go=[]
    for m in catalog:
        t=time.monotonic();p=Program(m);l=AR.local_one(p,m,T,R[p.key],S);g=AR.global_one(p,m,T,R[p.key],S);local.append(l);glob.append(g)
        lo.append(local_obs(p,m,T,R[p.key],S,l));go.append(global_obs(p,m,T,R[p.key],S,g))
        print('MODEL_SECONDS',m['id'],round(time.monotonic()-t,2),flush=True)
    summary=AR.analyze(local,glob,S,T,source)
    print('PRIMARY_FAILURES',json.dumps([[b['id'],b['failures'],b.get('oracleFailures',[])]for b in local+glob],separators=(',',':')),flush=True)
    print('PRIMARY',json.dumps(AR.compact(summary),separators=(',',':'),allow_nan=False),flush=True)
    obs=compact_observable(lo,go,S,source)
    print('OBSERVABLE',json.dumps(obs,separators=(',',':'),allow_nan=False),flush=True)
    if o.write:
        AP.dump(BASE/'catalog.json',catalog);AP.dump(BASE/'references.json.gz',refs);AP.dump(BASE/'reference-receipt.json',receipt)
        AP.dump(BASE/'local-observations.json.gz',local);AP.dump(BASE/'global-observations.json.gz',glob);AP.dump(BASE/'summary.json.gz',summary)
        AP.dump(BASE/'observable-local.json.gz',lo);AP.dump(BASE/'observable-global.json.gz',go);AP.dump(BASE/'observable-receipt.json',obs)
if __name__=='__main__':main()
