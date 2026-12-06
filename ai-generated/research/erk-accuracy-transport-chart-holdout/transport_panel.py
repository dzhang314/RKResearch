#!/usr/bin/env python3
"""Certified new-formulation panel; compare two exactly conjugate water charts."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import argparse,json,sys,math,statistics,time
# Invoke with the sibling analytic-nonpolynomial directory on PYTHONPATH.
import analytic_program as AP
import analytic_run as AR
import transport_models as M
from analytic_program import Q,G,ctx,arb,arb_series,cv,ep,fc,ub
AP.field=M.field
BITS=AR.BITS;HI=AR.HI;N=M.N;BASE=Path(__file__).resolve().parent
CHARTS=('shallow-water-conservative','shallow-water-primitive')

class Program(AP.Program):
    def oracle(self,q,t,y):
        x=tuple(map(Q,y));t=Q(t)
        # These are exact mathematical RHS evaluations at dyadic stage states.
        if self.key in (*CHARTS,'painleve-ii-log-determinant'):
            with G.context(precision=q):
                z=M.field(self.key,t,x,M.Ops(Q,None,None,None,None))
                return tuple(G.mpfr(a)for a in z)
        if self.key!='cahn-hilliard-logarithmic':return super().oracle(q,t,y)
        # Group logs with integer coefficients. This handles exact rational
        # cancellations (log of one) before interval rounding, without assuming
        # that the native implementation is algebraically simplified.
        n=len(x);rat=M.lap(tuple(-Q(5,2)*u-Q(1,8)*v for u,v in zip(x,M.lap(x))))
        assert all(-1<u<1 for u in x)
        a=tuple((1+u)/(1-u)for u in x);R=tuple(a[(i-1)%n]*a[(i+1)%n]/a[i]**2 for i in range(n))
        prev=ctx.prec
        try:
            for bits in (max(q+80,128),256,512,1024,2048):
                if bits<q+20:continue
                ctx.prec=bits;out=[]
                with G.context(precision=q):
                    for r,s in zip(rat,R):
                        if s==1:out.append(G.mpfr(r));continue
                        v=cv(r)+cv(s).log();lo,hi=G.mpfr(ep(v.lower())),G.mpfr(ep(v.upper()))
                        if lo!=hi:break
                        out.append(lo)
                if len(out)==n:return tuple(out)
            raise ArithmeticError('exact grouped logarithmic RHS rounding unresolved')
        finally:ctx.prec=prev

def ball_vector(center,radius):
    rr=Q(radius);return tuple(cv(Q(x)-rr).union(cv(Q(x)+rr))for x in center)
def endpoint_rows(m,r):
    return [(Q(z['h']),tuple(map(Q,m['states'][z['state']])),z)for z in r['local']]+[(Q(r['globalReference']['horizon']),tuple(map(Q,m['states'][0])),r['globalReference'])]
def ref_checks(catalog,refs):
    ctx.prec=448;R={r['id']:r for r in refs};C={m['id']:m for m in catalog};cl=C[CHARTS[0]];pa=C[CHARTS[1]]
    checks=dict(chartCoincidentPhysicalEnclosures=0,linearConservation=0,nonlinearPainleveIdentity=0,logEnergyStrictDecrease=0)
    for m in catalog:
        key=m['id']
        for h,y,z in endpoint_rows(m,R[key]):
            v=ball_vector(z['endpoint'],z['radiusUpper'])
            if key in CHARTS:
                y=M.physical(y,key);v=M.physical(v,key)
                assert (sum(v[:N])-cv(sum(y[:N]))).contains(0)
                assert (sum(v[N:])-cv(sum(y[N:]))).contains(0)
                checks['linearConservation']+=2
            elif key=='entropic-transport-dual-flow':
                assert (sum(v[:2])-sum(v[2:])-cv(sum(y[:2])-sum(y[2:]))).contains(0);checks['linearConservation']+=1
            elif key=='painleve-ii-log-determinant':
                q,u,r,_=v;assert (r-u*u+cv(h)*q*q+q**4).contains(0);checks['nonlinearPainleveIdentity']+=1
            else:
                assert key=='cahn-hilliard-logarithmic';assert (sum(v)-cv(sum(y))).contains(0);checks['linearConservation']+=1
                def energy(x):
                    return sum((1+u)*(1+u).log()+(1-u)*(1-u).log()-cv(Q(5,4))*u*u for u in x)+sum((x[(i+1)%len(x)]-x[i])**2/16 for i in range(len(x)))
                assert energy(v)<energy(tuple(map(cv,y)));checks['logEnergyStrictDecrease']+=1
    for (_,yc,rc),(_,yp,rp)in zip(endpoint_rows(cl,R[CHARTS[0]]),endpoint_rows(pa,R[CHARTS[1]])):
        assert M.physical(yp,CHARTS[1])==yc
        a=ball_vector(rc['endpoint'],rc['radiusUpper']);b=M.physical(ball_vector(rp['endpoint'],rp['radiusUpper']),CHARTS[1])
        assert all((x-y).contains(0)for x,y in zip(a,b));checks['chartCoincidentPhysicalEnclosures']+=1
    return checks

def phys_inc(y,d,key):
    y=tuple(map(Q,y));z=tuple(a+Q(b)for a,b in zip(y,d))
    a,b=M.physical(z,key),M.physical(y,key);return tuple(x-w for x,w in zip(a,b))
def phys_ball_inc(P,T,y,h):
    u=tuple(map(cv,y));d=AR.ball_step(P,T,u,cv(h),arb(0));a=M.physical(tuple(x+w for x,w in zip(u,d)),P.key);b=M.physical(u,P.key)
    return tuple(x-w for x,w in zip(a,b))
def physical_signed(P,T,y,p,truth):
    n=p+2;ctx.cap=n+1;u=tuple(arb_series([cv(x)],prec=n+1)for x in y);h=arb_series([0,1],prec=n+1)
    d=AR.ball_step(P,T,u,h,arb(0));v=M.physical(tuple(x+z for x,z in zip(u,d)),P.key);w=M.physical(u,P.key)
    R=[tuple(fc(a-b,j)-c[j]for a,b,c in zip(v,w,truth))for j in range(1,n+1)]
    check=sum(a.contains(0)for row in R[:p]for a in row);assert check==p*len(y)
    return R[p],R[p+1],check
def drift_inc(z):
    return float(abs(sum(z[:N]))),float(abs(sum(z[N:])))
def drift_state(y,y0,key):
    z=M.physical(tuple(map(Q,y)),key);u=M.physical(tuple(map(Q,y0)),key)
    return drift_inc(tuple(a-b for a,b in zip(z,u)))
def chart_local(catalog,refs,S,T):
    ctx.prec=448;P=[Program(next(m for m in catalog if m['id']==k))for k in CHARTS];H=Q(P[0].m['h']);out=[];failure=[];checks=0;maxBound=0.;minSep=math.inf;momentumCert=0
    rr=next(r for r in refs if r['id']==CHARTS[0]);R={(v['state'],v['div']):v for v in rr['local']}
    with G.context(precision=HI):
        for i in range(3):
            ys=[tuple(map(Q,v.m['states'][i]))for v in P];assert M.physical(ys[1],CHARTS[1])==ys[0]
            truthSeries=P[0].true_series(0,ys[0],1,14)
            for name,meta in S.items():
                p=meta['order'];z=T[name];exact=AR.bt(z['intervals']);high=AR.qt(z['rounded'][str(HI)])
                sig=[physical_signed(v,exact,y,p,truthSeries)for v,y in zip(P,ys)];checks+=sum(t[2]for t in sig)
                hs=[AR.stepper(v,high,HI)for v in P]
                qs={q:AR.qt(z['rounded'][str(q)])for q in BITS};qb={q:AR.bt(z['rounded'][str(q)])for q in BITS}
                step={q:[(AR.stepper(v,qs[q],HI),AR.stepper(v,qs[q],q))for v in P]for q in BITS}
                for div in (1,2,4):
                    h=H/div;ref=R[i,div];target=tuple(Q(x)-a for x,a in zip(ref['endpoint'],ys[0]));floor=float(Q(ref['radiusUpper']))
                    rec=dict(method=name,state=i,div=div,charts={})
                    for a,(v,y,s,c) in enumerate(zip(P,ys,hs,sig)):
                        try:
                            d,_,bad=s(0,y,h)
                            if bad:raise ArithmeticError('guard')
                            di=phys_inc(y,d,v.key);ex=phys_ball_inc(v,exact,y,h);w=AR.exact_difference_bound(ex,di)
                            tr=AR.err(di,target);sep=tr/(floor+w);maxBound=max(maxBound,w);minSep=min(minSep,sep)
                            if sep<=1000:raise ArithmeticError('reference floor')
                            a0,a1,_=c;h0=cv(h);pred=AR.nb(tuple(h0**(p+1)*x for x in a0));pred2=AR.nb(tuple(h0**(p+1)*(x+h0*y)for x,y in zip(a0,a1)))
                            ms,mm=drift_inc(di)
                            # Conservation is exact in the conservative chart;
                            # a strictly nonzero Arb sum certifies primitive drift.
                            assert sum(ex[:N]).contains(0)
                            if a==0:assert sum(ex[N:]).contains(0)
                            momNonzero=not sum(ex[N:]).contains(0)
                            momentumCert+=int(a==1 and momNonzero)
                            e=dict(truncation=tr,principal=pred[0],twoGrade=pred2[0],intervalBound=w,massDrift=ms,momentumDrift=mm,
                                   momentumCertifiedNonzero=momNonzero,formats={})
                            for q in BITS:
                                try:
                                    hy,ly=step[q][a];co,_,bc=hy(0,y,h);lo,loy,bl=ly(0,y,h)
                                    if bc or bl:raise ArithmeticError('guard')
                                    ci=phys_inc(y,co,v.key);li=phys_inc(y,lo,v.key);cw=AR.exact_difference_bound(phys_ball_inc(v,qb[q],y,h),ci)
                                    maxBound=max(maxBound,cw);ma,mo=drift_state(loy,y,v.key)
                                    e['formats'][str(q)]=dict(coefficient=AR.informative(AR.err(ci,di),cw+w),arithmetic=AR.informative(AR.err(li,ci),cw),
                                     totalIncrement=AR.err(li,target),storedTotal=AR.err(M.physical(tuple(map(Q,loy)),v.key),tuple(map(Q,ref['endpoint']))),massDrift=ma,momentumDrift=mo)
                                except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as exn:failure.append([name,i,div,v.key,q,str(exn)])
                            rec['charts'][v.key]=e
                        except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as exn:failure.append([name,i,div,v.key,'intended',str(exn)])
                    if rec['charts']:out.append(rec)
            print('chart local state',i,'rows',len(out),'failures',len(failure),flush=True)
    return dict(rows=out,failures=failure,signedLowerComponentsChecked=checks,maxIntervalBound=maxBound,minTruthSeparation=minSep,primitiveMomentumCertifiedNonzero=momentumCert)
def chart_global(catalog,refs,S,T):
    ctx.prec=448;P=[Program(next(m for m in catalog if m['id']==k))for k in CHARTS];H=Q(P[0].m['h']);out=[];failure=[];maxBound=0.;minSep=math.inf;momentumCert=0
    ref=next(r for r in refs if r['id']==CHARTS[0])['globalReference'];target=tuple(map(Q,ref['endpoint']));floor=float(Q(ref['radiusUpper']))
    ys=[tuple(map(Q,v.m['states'][0]))for v in P]
    with G.context(precision=HI):
        for name,meta in S.items():
            z=T[name];exact=AR.bt(z['intervals']);high=AR.qt(z['rounded'][str(HI)])
            hs=[AR.stepper(v,high,HI)for v in P]
            qs={q:AR.qt(z['rounded'][str(q)])for q in BITS};qb={q:AR.bt(z['rounded'][str(q)])for q in BITS}
            step={q:[(AR.stepper(v,qs[q],HI),AR.stepper(v,qs[q],q))for v in P]for q in BITS}
            for div in (1,2):
                h=H/div;n=8*div;rec=dict(method=name,div=div,charts={})
                for a,(v,y,s)in enumerate(zip(P,ys,hs)):
                    try:
                        Y,bad=AR.traj(s,y,h,n)
                        if bad:raise ArithmeticError('guard')
                        yi=M.physical(tuple(map(Q,Y)),v.key);ex=M.physical(AR.ball_traj(v,exact,y,h,n),v.key);w=AR.exact_difference_bound(ex,yi)
                        tr=AR.err(yi,target);sep=tr/(floor+w);maxBound=max(maxBound,w);minSep=min(minSep,sep)
                        if sep<=1000:raise ArithmeticError('reference floor')
                        ma,mo=drift_state(Y,y,v.key);base=M.physical(y,v.key)
                        assert (sum(ex[:N])-cv(sum(base[:N]))).contains(0)
                        cert=not(sum(ex[N:])-cv(sum(base[N:]))).contains(0)
                        if a==0:assert not cert
                        momentumCert+=int(a==1 and cert)
                        e=dict(truncation=tr,intervalBound=w,massDrift=ma,momentumDrift=mo,momentumCertifiedNonzero=cert,formats={})
                        for q in BITS:
                            try:
                                hy,ly=step[q][a];co,bc=AR.traj(hy,y,h,n);lo,bl=AR.traj(ly,y,h,n)
                                if bc or bl:raise ArithmeticError('guard')
                                ci=M.physical(tuple(map(Q,co)),v.key);li=M.physical(tuple(map(Q,lo)),v.key)
                                cw=AR.exact_difference_bound(M.physical(AR.ball_traj(v,qb[q],y,h,n),v.key),ci);maxBound=max(maxBound,cw);ma,mo=drift_state(lo,y,v.key)
                                e['formats'][str(q)]=dict(coefficient=AR.informative(AR.err(ci,yi),cw+w),arithmetic=AR.informative(AR.err(li,ci),cw),
                                  total=AR.err(li,target),massDrift=ma,momentumDrift=mo)
                            except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as exn:failure.append([name,div,v.key,q,str(exn)])
                        rec['charts'][v.key]=e
                    except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as exn:failure.append([name,div,v.key,'intended',str(exn)])
                if rec['charts']:out.append(rec)
    print('chart global rows',len(out),'failures',len(failure),flush=True)
    return dict(rows=out,failures=failure,maxIntervalBound=maxBound,minTruthSeparation=minSep,primitiveMomentumCertifiedNonzero=momentumCert)

def chart_summary(block,S,isLocal):
    rows=[r for r in block['rows']if len(r['charts'])==2];orders=sorted({S[r['method']]['order']for r in rows})
    def stats(x):
        return dict(n=len(x),minimum=min(x),median=statistics.median(x),maximum=max(x),primitiveBetter=sum(t<1 for t in x)/len(x))if x else dict(n=0)
    def cmp(a,b):return (a>b)-(a<b)
    ans={}
    for p in orders:
        z=[r for r in rows if S[r['method']]['order']==p]
        a=[(r['charts'][CHARTS[0]],r['charts'][CHARTS[1]])for r in z];rat=[v['truncation']/u['truncation']for u,v in a]
        out=dict(truncationRatio=stats(rat))
        # Rank reversal on the same physical problem, grouped by constructor pair.
        cases=defaultdict(list)
        for r in z:cases[r.get('state',0),r['div']].append(r)
        pairs=defaultdict(list)
        for v in cases.values():
            for r,s in combinations(v,2):
                f,g=S[r['method']]['family'],S[s['method']]['family']
                if f==g:continue
                x=cmp(r['charts'][CHARTS[0]]['truncation'],s['charts'][CHARTS[0]]['truncation'])
                y=cmp(r['charts'][CHARTS[1]]['truncation'],s['charts'][CHARTS[1]]['truncation'])
                if x and y:pairs[tuple(sorted((f,g)))].append(float(x==y))
        out['physicalTruncationRankConcordance']=statistics.mean([statistics.mean(v)for v in pairs.values()])if pairs else None
        if isLocal:
            for key in ('principal','twoGrade'):
                pairs=[(math.log2(v['truncation']/u['truncation']),math.log2(v[key]/u[key]))for u,v in a if u[key]and v[key]]
                den=sum(x*x for x,y in pairs);out[key+'ChartRatioSkill']=1-sum((x-y)**2 for x,y in pairs)/den if den else None
        out['formats']={}
        for q in BITS:
            v=[(u['formats'][str(q)],w['formats'][str(q)])for u,w in a if str(q)in u['formats']and str(q)in w['formats']]
            F={}
            for key in (('coefficient','arithmetic','totalIncrement','storedTotal')if isLocal else ('coefficient','arithmetic','total')):
                F[key+'Ratio']=stats([b[key]/a[key]for a,b in v if a[key]is not None and b[key]is not None and a[key]>0])
            F['momentumDriftMedian']=[statistics.median([a['momentumDrift']for a,b in v]),statistics.median([b['momentumDrift']for a,b in v])]if v else None
            out['formats'][str(q)]=F
        ans[str(p)]=out
    return dict(orders=ans,completePairs=len(rows),failures=block['failures'],primitiveMomentumCertifiedNonzero=block['primitiveMomentumCertifiedNonzero'],
      maxCoarseIntervalBound=block['maxIntervalBound'],minTruthSeparation=block['minTruthSeparation'],rawSHA256=AR.digest(block),
      signedLowerComponentsChecked=block.get('signedLowerComponentsChecked'))

def main():
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');a.add_argument('--refs-only',action='store_true')
    a.add_argument('--skip-charts',action='store_true');args=a.parse_args()
    root=args.source.resolve();source=root/'erk-accuracy-memory-electrodiffusion-holdout';catalog=M.generate();checks=M.model_checks()
    refs=[]
    for m in catalog:
        t=time.monotonic();r=AP.refs_one(m);refs.append(r)
        print('REF',m['id'],max(float(Q(z['radiusUpper']))for z in r['local']),float(Q(r['globalReference']['radiusUpper'])),r['localSegments'],len(r['globalReference']['certificates']),r['maxDOP853RMS'],'seconds',round(time.monotonic()-t,2),flush=True)
    rc=ref_checks(catalog,refs);receipt=dict(modelChecks=checks,referenceChecks=rc,catalogSHA256=AR.digest(catalog),referencesSHA256=AR.digest(refs),
      maxLocalRadius=max(float(Q(z['radiusUpper']))for r in refs for z in r['local']),maxGlobalRadius=max(float(Q(r['globalReference']['radiusUpper']))for r in refs),
      maxDOP853=max(r['maxDOP853RMS']for r in refs),localEndpoints=sum(len(r['local'])for r in refs),globalEndpoints=len(refs),localSegments=sum(r['localSegments']for r in refs),
      globalSegments=sum(len(r['globalReference']['certificates'])for r in refs))
    print('REFERENCE_RECEIPT',json.dumps(receipt,separators=(',',':')),flush=True)
    if args.write:AP.dump(BASE/'catalog.json',catalog);AP.dump(BASE/'references.json.gz',refs);AP.dump(BASE/'model-reference-checks.json',receipt)
    if args.refs_only:return
    S={m['id']:m for m in AP.read(source/'methods.json')};T={m['id']:m for m in AP.read(source/'format-tables.json.gz')};R={r['id']:r for r in refs};local=[];glob=[]
    for m in catalog:
        if not m['primary']:continue
        P=Program(m);local.append(AR.local_one(P,m,T,R[P.key],S));glob.append(AR.global_one(P,m,T,R[P.key],S))
    summary=AR.analyze(local,glob,S,T,source)
    if args.write:
        AP.dump(BASE/'local-observations.json.gz',local);AP.dump(BASE/'global-observations.json.gz',glob);AP.dump(BASE/'summary.json.gz',summary)
    print('PRIMARY_FAILURES',json.dumps([(z['id'],z['failures'],z.get('oracleFailures',[]))for z in local+glob],separators=(',',':')),flush=True)
    print('PRIMARY_RESULT',json.dumps(AR.compact(summary),separators=(',',':'),allow_nan=False),flush=True)
    if not args.skip_charts:
        l=chart_local(catalog,refs,S,T);g=chart_global(catalog,refs,S,T);c=dict(local=chart_summary(l,S,True),global_=chart_summary(g,S,False))
        if args.write:
            AP.dump(BASE/'chart-local.json.gz',l);AP.dump(BASE/'chart-global.json.gz',g);AP.dump(BASE/'chart-summary.json.gz',c)
        print('CHART_RESULT',json.dumps(c,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
