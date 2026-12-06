#!/usr/bin/env python3
"""Analytic RHS holdout with certified reference and exact-tableau intervals.

Reuse pinned method inventory and equal-family/model comparison code. This
script can run without creating any files; --write optionally archives compact
raw observations and the analysis. No numerical RHS surrogate is used.
"""
from pathlib import Path
import argparse,hashlib,json,math,time,sys
from copy import deepcopy
import importlib.util
from analytic_program import Program,cv,fc,ub,read,dump,BASE,Q,G,ctx,arb,arb_series,ep

BITS=(11,24,53,113);HI=320

def qt(z):return tuple(tuple(Q(a)for a in r)for r in z[0]),tuple(Q(a)for a in z[1])
def bc(z):return cv(z)if isinstance(z,str)else cv(z[0]).union(cv(z[1]))
def bt(z):return tuple(tuple(bc(a)for a in r)for r in z[0]),tuple(bc(a)for a in z[1])
def qstate(y,bits):
    with G.context(precision=bits):return tuple(Q(G.mpfr(v))for v in y)

def stepper(P,T,bits,oracle=False):
    A,b=T
    with G.context(precision=bits):
        F=G.mpfr;zero=F(0);a=tuple(tuple((j,F(v))for j,v in enumerate(r)if v)for r in A)
        w=tuple((j,F(v))for j,v in enumerate(b)if v)
        f=P.evaluator(F)
    def step(t,y,h):
        with G.context(precision=bits):
            F=G.mpfr;t=F(t);h=F(h);y=tuple(map(F,y));K=[];bad=not P.guard(y)
            def comb(row):
                z=[zero]*P.d
                for j,v in row:z=[q+v*x for q,x in zip(z,K[j])]
                return tuple(h*x for x in z)
            for row in a:
                u=tuple(x+q for x,q in zip(y,comb(row)))if row else y
                bad|=not P.guard(u);c=sum((v for j,v in row),zero);clock=t+h*c
                K.append(P.oracle(bits,clock,u)if oracle else f(clock,u))
            delta=comb(w);out=tuple(x+q for x,q in zip(y,delta));bad|=not P.guard(out)
            if not all(G.is_finite(x)for x in (*delta,*out)):raise ArithmeticError('nonfinite stage result')
            return delta,out,bad
    return step

def ball_step(P,T,y,h,t):
    A,b=T;K=[];zero=arb(0)
    def comb(row):
        z=[zero]*P.d
        for j,v in enumerate(row):
            if not v.is_zero():z=[q+v*x for q,x in zip(z,K[j])]
        return tuple(h*x for x in z)
    for row in A:
        u=tuple(x+q for x,q in zip(y,comb(row)));c=sum(row,zero);K.append(P.ball(t+h*c,u))
    return comb(b)

def signed(P,T,y,p,truth,rounded=False):
    N=3 if rounded else p+2;ctx.cap=N+1
    Y=tuple(arb_series([cv(v)],prec=N+1)for v in y);h=arb_series([0,1],prec=N+1)
    Z=ball_step(P,T,Y,h,arb(0));a=[tuple(fc(z,n)-w[n]for z,w in zip(Z,truth))for n in range(1,N+1)]
    if rounded:return a
    check=sum(x.contains(0)for n in range(p)for x in a[n])
    assert check==p*P.d,('signed order check',P.key,p,check)
    return a[p],a[p+1],check

def nb(v):
    c=math.sqrt(sum(float(x.mid())**2 for x in v)/len(v));r=math.sqrt(sum(float(x.rad())**2 for x in v)/len(v))
    if not math.isfinite(c+r):raise ArithmeticError('nonfinite signed norm')
    return [c,r]if c>10*r or c==r==0 else [None,r]

def context(P,y):
    # This is the same heuristic K_context as the earlier polynomial panel.
    # Point Jacobian entries, not a rigorous worst-case roundoff model.
    ctx.cap=2;y=tuple(cv(v)for v in y);F=P.ball(arb(0),y);f2=sum(float(v.mid())**2 for v in F)
    if f2<=0:raise ArithmeticError('zero slope context')
    v=0.
    for j,x in enumerate(y):
        a=tuple(arb_series([u,arb(int(i==j))],prec=2)for i,u in enumerate(y));D=P.ball(arb(0),a)
        v+=sum((float(fc(w,1).mid())*float(x.mid()))**2 for w in D)
    return v/f2,math.sqrt(f2/P.d)

def err(a,b):
    return float(G.sqrt(sum((G.mpfr(x)-G.mpfr(y))**2 for x,y in zip(a,b))/len(a)))
def exact_difference_bound(ex,v):
    return float(max(ub(x-cv(Q(y)))for x,y in zip(ex,v)))
def informative(e,r):
    # An unresolved tiny error is not counted as an exact tie or a failure.
    return e if e>10*r or (e==r==0)else None
def checked_ball_step(P,T,y,h,t,computed):
    ex=ball_step(P,T,tuple(map(cv,y)),cv(h),cv(t));w=exact_difference_bound(ex,computed)
    assert w<1e-70*(1+max(map(abs,map(float,y)))),(P.key,'intended interval discrepancy',w)
    return w

def local_one(P,m,T,refs,S,oracle=True):
    ctx.prec=448;H=Q(m['h']);R={(r['state'],r['div']):r for r in refs['local']};out=[];fail=[];oracleFailures=[]
    signedChecks=0;boundmax=0.;ratio=math.inf;nunresolved=0
    with G.context(precision=HI):
        for i,s in enumerate(m['states']):
            y=tuple(map(Q,s));truthSeries=P.true_series(Q(0),y,Q(1),14)
            cxs={q:(qstate(y,q),context(P,qstate(y,q)))for q in BITS}
            # The frozen states and step sizes are binary exact at every format.
            assert all(v[0]==y for v in cxs.values())
            for k,meta in S.items():
                p=meta['order'];Z=T[k];intended=qt(Z['rounded'][str(HI)]);exact=bt(Z['intervals'])
                Ts={q:qt(Z['rounded'][str(q)])for q in BITS};Bs={q:bt(Z['rounded'][str(q)])for q in BITS}
                a,b,n=signed(P,exact,y,p,truthSeries);signedChecks+=n
                leaks={q:signed(P,Bs[q],y,p,truthSeries,True)for q in BITS}
                hiStep=stepper(P,intended,HI);steps={q:(stepper(P,Ts[q],HI),stepper(P,Ts[q],q))for q in BITS}
                oracles={q:stepper(P,Ts[q],q,True)for q in BITS}if oracle else {}
                for div in (1,2,4):
                    h=H/div;ref=R[i,div];truth=tuple(map(Q,ref['endpoint']));floor=float(Q(ref['radiusUpper']))
                    delta=tuple(G.mpfr(v)-G.mpfr(w)for v,w in zip(truth,y))
                    try:
                        hi,hy,bad=hiStep(0,y,h);assert not bad,'stage/domain guard'
                        width=checked_ball_step(P,exact,y,h,Q(0),hi);boundmax=max(boundmax,width);tr=err(hi,delta)
                        if tr<=1000*(floor+width):fail.append([k,i,div,'intended','reference floor']);continue
                        ratio=min(ratio,tr/(floor+width));h0=cv(h)
                        pred=nb(tuple(h0**(p+1)*v for v in a));pred2=nb(tuple(h0**(p+1)*(v+h0*w)for v,w in zip(a,b)))
                        rec=dict(method=k,state=i,div=div,truncation=tr,truthRadius=floor,exactStepDifferenceBound=width,
                                 principal=pred[0],principalRadius=pred[1],twoGrade=pred2[0],twoGradeRadius=pred2[1],formats={})
                        for q in BITS:
                            try:
                                yq,(rho,slope)=cxs[q];hs,ls=steps[q];co,_,bh=hs(0,yq,h);lo,outlo,bl=ls(0,yq,h)
                                if bh or bl:fail.append([k,i,div,str(q),'stage/domain guard']);continue
                                cw=checked_ball_step(P,Bs[q],yq,h,Q(0),co);boundmax=max(boundmax,cw)
                                lc=informative(err(co,hi),cw+width);ar=informative(err(lo,co),cw)
                                nunresolved+=int(lc is None)+int(ar is None)
                                vv=leaks[q];lp=nb(tuple(h0*x+h0**2*u+h0**3*v for x,u,v in zip(*vv)))
                                sc=meta['format'][str(q)];kc=math.sqrt(sc['outEnergy']+sc['storeEnergy']+rho*sc['stageEnergy'])
                                den=2.**(-q)*float(h)*slope;stored=informative(err(outlo,tuple(G.mpfr(x)+v for x,v in zip(yq,co))),cw)
                                fmt=dict(coefficient=lc,input=0.,arithmetic=ar,arithmeticNormalized=ar/den if ar is not None else None,
                                         totalIncrement=err(lo,delta),storedArithmetic=stored,storedTotal=err(outlo,truth),
                                         signedLeak3=lp[0],signedLeak3Radius=lp[1],rho=rho,Kcontext=kc,roundedExactStepDifferenceBound=cw)
                                if q in oracles:
                                    try:
                                        oo,_,bo=oracles[q](0,yq,h)
                                        if bo:raise ArithmeticError('stage/domain guard')
                                        ea=informative(err(oo,co),cw);fmt['oracleArithmetic']=ea;fmt['oracleNormalized']=ea/den if ea is not None else None
                                        fmt['rhsExpressionDifference']=err(lo,oo)
                                    except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:
                                        oracleFailures.append([k,i,div,q,str(e)])
                                rec['formats'][str(q)]=fmt
                            except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:fail.append([k,i,div,str(q),str(e)])
                        out.append(rec)
                    except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:fail.append([k,i,div,'intended',str(e)])
            print(P.key,'local state',i,'records',len(out),'failures',len(fail),'oracle failures',len(oracleFailures),flush=True)
    return dict(id=P.key,observations=out,failures=fail,oracleFailures=oracleFailures,signedLowerComponentsChecked=signedChecks,
                maxExactIntendedStepBound=boundmax,minTruncationToTruthRadius=ratio,unresolvedChannels=nunresolved)

def traj(step,y,h,n):
    y=tuple(y);bad=False
    for j in range(n):_,y,x=step(j*h,y,h);bad|=x
    return y,bad
def ball_traj(P,T,y,h,n):
    y=tuple(map(cv,y))
    for j in range(n):
        z=ball_step(P,T,y,cv(h),cv(j*h));y=tuple(a+b for a,b in zip(y,z))
    return y

def global_one(P,m,T,refs,S):
    ctx.prec=448;H=Q(m['h']);y=tuple(map(Q,m['states'][0]));ref=refs['globalReference'];truth=tuple(map(Q,ref['endpoint']))
    floor=float(Q(ref['radiusUpper']));out=[];fail=[];ratio=math.inf;boundmax=0.;nunresolved=0
    with G.context(precision=HI):
        for k,meta in S.items():
            Z=T[k];exact=bt(Z['intervals']);stepHi=stepper(P,qt(Z['rounded'][str(HI)]),HI)
            Ts={q:qt(Z['rounded'][str(q)])for q in BITS};Bs={q:bt(Z['rounded'][str(q)])for q in BITS}
            steps={q:(stepper(P,Ts[q],HI),stepper(P,Ts[q],q))for q in BITS}
            for div in (1,2):
                h=H/div;n=8*div
                try:
                    hi,bad=traj(stepHi,y,h,n)
                    if bad:raise ArithmeticError('stage/domain guard')
                    width=exact_difference_bound(ball_traj(P,exact,y,h,n),hi);tr=err(hi,truth);boundmax=max(boundmax,width)
                    if tr<=1000*(floor+width):fail.append([k,div,'intended','reference floor']);continue
                    ratio=min(ratio,tr/(floor+width));rec=dict(method=k,div=div,truncation=tr,truthRadius=floor,exactStepDifferenceBound=width,formats={})
                    for q in BITS:
                        try:
                            hs,ls=steps[q];yq=qstate(y,q);assert yq==y;co,bc=traj(hs,yq,h,n);lo,bl=traj(ls,yq,h,n)
                            if bc or bl:raise ArithmeticError('stage/domain guard')
                            cw=exact_difference_bound(ball_traj(P,Bs[q],yq,h,n),co);boundmax=max(boundmax,cw)
                            lc=informative(err(co,hi),width+cw);ar=informative(err(lo,co),cw);nunresolved+=int(lc is None)+int(ar is None)
                            rec['formats'][str(q)]=dict(coefficient=lc,input=0.,arithmetic=ar,total=err(lo,truth),roundedExactStepDifferenceBound=cw)
                        except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:fail.append([k,div,str(q),str(e)])
                    out.append(rec)
                except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:fail.append([k,div,'intended',str(e)])
    print(P.key,'global records',len(out),'failures',len(fail),flush=True)
    return dict(id=P.key,observations=out,failures=fail,minTruncationToTruthRadius=ratio,maxExactIntendedStepBound=boundmax,unresolvedChannels=nunresolved)

def canonical(z):return (json.dumps(z,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()
def digest(z):return hashlib.sha256(canonical(z)).hexdigest()
def analyze(local,glob,S,T,source):
    # Share the published earlier equal-mechanism/equal-pedigree analysis.
    # Only change is explicitly dropping unresolved/absent truth channels.
    sys.path.append(str(source));spec=importlib.util.spec_from_file_location('old_analysis',source/'analyze.py')
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    S=deepcopy(S)
    for t in T.values():
        for q in BITS:S[t['id']]['format'][str(q)]['sumAbsB']=float(sum(abs(Q(x))for x in t['rounded'][str(q)][1]))
    def subset(kind,data):
        if kind.endswith('truncation'):return data
        target='arithmetic' if kind=='global-arithmetic' else kind
        return [{**b,'observations':[{**r,'formats':{q:e for q,e in r['formats'].items()if e.get(target)is not None}}for r in b['observations']]} for b in data]
    orders=sorted({m['order']for m in S.values()});result={}
    for kind in ('local-truncation','global-truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic','global-arithmetic'):
        data=subset(kind,glob if kind.startswith('global-')else local)
        if any(b['observations']for b in data):result[kind]=[mod.compare(kind,data,S,p)for p in orders]
    result['coefficientByPrecision']={str(q):[mod.compare('coefficient',subset('coefficient',local),S,p,bits=q)for p in orders]for q in BITS}
    # Dominance is conditional on these two resolved truth channels.
    clean=[{**b,'observations':[{**r,'formats':{q:e for q,e in r['formats'].items()if e.get('arithmetic')is not None and e.get('coefficient')is not None}}for r in b['observations']]}for b in local]
    result['dominance']=mod.dominance(clean,S)
    # Same case and constructor-pair weighting as above. This compares two
    # fully specified arithmetic implementations, *not* an intrinsic property.
    from collections import defaultdict
    from itertools import combinations
    byOrder=defaultdict(lambda:defaultdict(list));ratioRows=defaultdict(list);different=defaultdict(list)
    for b in local:
        cases=defaultdict(list)
        for r in b['observations']:
            p=S[r['method']]['order']
            for q,e in r['formats'].items():
                if e.get('arithmetic')is None or e.get('oracleArithmetic')is None:continue
                cases[p,r['state'],r['div'],q].append(r);key=(b['id'],q)
                if e['oracleArithmetic']>0:ratioRows[key].append(e['arithmetic']/e['oracleArithmetic'])
                different[key].append(e['rhsExpressionDifference']>0)
        for (p,_,_,q),rows in cases.items():
            for a,c in combinations(rows,2):
                u,v=S[a['method']]['family'],S[c['method']]['family']
                if u==v:continue
                e,f=a['formats'][q],c['formats'][q];x=mod.comp(e['arithmetic'],f['arithmetic']);y=mod.comp(e['oracleArithmetic'],f['oracleArithmetic'])
                if x and y:byOrder[p][b['id'],tuple(sorted((u,v)))].append(float(x==y))
    result['rhsRoundOnceRankConcordance']={}
    for p,rows in byOrder.items():
        z=defaultdict(list)
        for (m,_),v in rows.items():z[m].append(mod.mean(v))
        result['rhsRoundOnceRankConcordance'][str(p)]=mod.mean([mod.mean(v)for v in z.values()])
    result['rhsNativeToOnceRoundedMedianRatio']={a+'/'+q:mod.med(v)for (a,q),v in ratioRows.items()}
    result['rhsExpressionDifferenceFraction']={a+'/'+q:mod.mean(v)for (a,q),v in different.items()}
    def count(data):
        return dict(models=len(data),records=sum(len(b['observations'])for b in data),formats=sum(len(r['formats'])for b in data for r in b['observations']),
          failures=sum(len(b['failures'])for b in data),oracleFailures=sum(len(b.get('oracleFailures',[]))for b in data),unresolved=sum(b['unresolvedChannels']for b in data),
          minTruthSeparation=min(b['minTruncationToTruthRadius']for b in data)if data else None,
          maxIntervalStepOrEndpointDifference=max(b['maxExactIntendedStepBound']for b in data)if data else None)
    result['coverage']=dict(local=count(local),global_ = count(glob),signedLowerComponents=sum(b['signedLowerComponentsChecked']for b in local),
       tableauCount=len(S),familiesByOrder={str(p):len({m['family']for m in S.values()if m['order']==p})for p in orders},
       localSHA256=digest(local),globalSHA256=digest(glob))
    return result
def compact(z):
    ans={}
    for k,v in z.items():
        if isinstance(v,list):ans[k]=[[m['order'],m['familyPairs'],{a:[b['skill'],b['rank'],b['magnitudeCoverage'],b['rankCoverage']]for a,b in m['scores'].items()}]for m in v]
        elif k!='coefficientByPrecision':ans[k]=v
    return ans
def main():
    a=argparse.ArgumentParser();a.add_argument('--method-source',type=Path,required=True);a.add_argument('--ids',nargs='*');a.add_argument('--methods',nargs='*')
    a.add_argument('--no-oracle',action='store_true');a.add_argument('--local-only',action='store_true');a.add_argument('--write',action='store_true');args=a.parse_args()
    source=args.method_source.resolve();M=[m for m in read(BASE/'catalog.json')if not args.ids or m['id']in args.ids]
    S={m['id']:m for m in read(source/'methods.json')if not args.methods or m['id']in args.methods};T={m['id']:m for m in read(source/'format-tables.json.gz')if m['id']in S}
    R={m['id']:m for m in read(BASE/'references.json.gz')};local=[];glob=[];assert set(S)==set(T)
    for m in M:
        t=time.monotonic();P=Program(m);local.append(local_one(P,m,T,R[P.key],S,not args.no_oracle))
        if not args.local_only:glob.append(global_one(P,m,T,R[P.key],S))
        print(P.key,'seconds',round(time.monotonic()-t,2),flush=True)
    r=analyze(local,glob,S,T,source)
    if args.write:
        dump(BASE/'local-observations.json.gz',local);dump(BASE/'global-observations.json.gz',glob);dump(BASE/'summary.json.gz',r)
    print('FAILURES',json.dumps([(b['id'],b['failures'],b.get('oracleFailures',[]))for b in local+glob],ensure_ascii=False,separators=(',',':')),flush=True)
    print('RESULT',json.dumps(compact(r),ensure_ascii=False,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
