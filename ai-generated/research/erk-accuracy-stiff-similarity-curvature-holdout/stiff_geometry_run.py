#!/usr/bin/env python3
"""Three distinct IVPs, exact-flow references, and an exact binary chart control."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import argparse,json,statistics,time,sys,math
import sympy as S
import numpy as np
import analytic_program as AP
import analytic_run as AR
import stiff_geometry_models as M
from analytic_program import G,Q,ctx,arb,cv,ub,ep
BITS=AR.BITS;HI=AR.HI;BASE=Path(__file__).resolve().parent
AP.field=M.field
class Program(AP.Program):
    def oracle(self,q,t,y):
        # All models are rational. Exact dyadic inputs, rational evaluation,
        # then one RNE conversion (also handles exact midpoint ties).
        o=AP.Ops(Q,None,None,None,None)
        fw=M.field(self.key,Q(t),tuple(map(Q,y)),o)
        with G.context(precision=q):return tuple(G.mpfr(v)for v in fw)
AP.Program=Program

def mass(y):return Q(y[0])+Q(y[1])/M.SCALE+Q(y[2])
def phys(y):return M.to_physical(tuple(map(Q,y)),Q)
def check_refs(catalog,refs):
    by={z['id']:z for z in refs};ro=by['robertson-stiff-scaled'];states=catalog[0]['states'];mc=[]
    for r in ro['local']+[dict(ro['globalReference'],state=0)]:
        err=abs(mass(r['endpoint'])-mass(states[r['state']]))
        bound=(2+Q(1,M.SCALE))*Q(r['radiusUpper'])
        assert err<=bound;mc.append(dict(state=r['state'],div=r.get('div',0),error=float(err),bound=float(bound)))
    cal=[]
    for key,y,h,true in [('ricci-su2-diagonal',[Q(1)]*3,Q(1,128),[Q(31,32)]*3),
                          ('falkner-skan-ivp',[Q(0),Q(1),Q(0)],Q(1,16),[Q(1,16),Q(1),Q(0)])]:
        m=next(m for m in catalog if m['id']==key);P=Program(m);v,r,c=P.advance(0,y,h)
        e=max(abs(a-b)for a,b in zip(v,true));assert e<=r
        cal.append(dict(id=key,exactFlowDifference=float(e),referenceRadius=float(r),segments=len(c)))
    out=[]
    for m in catalog:
        if not m['primary']:continue
        x=S.symbols(m['variables']);F=S.Matrix(list(map(S.sympify,m['equations'])));J=F.jacobian(x);ss=[]
        for y in m['states']:
            J0=J.subs(dict(zip(x,map(S.Rational,y))));norm=max(sum(abs(z)for z in J0.row(i))for i in range(len(x)))
            eig=np.linalg.eigvals(np.array(J0,float))*float(Q(m['h']))
            ss.append(dict(hJacobianInfinityNorm=float(Q(str(norm))*Q(m['h'])),hEigenvaluesSorted=sorted([[float(z.real),float(z.imag)]for z in eig])))
        out.append(dict(id=m['id'],states=ss))
    return dict(symbolic=M.checks(),robertsonMassChecks=mc,exactFlowCalibrations=cal,localScaledJacobianChecks=out,
                jacobianEigenvalueNote='Numerical eigensystem for initial-point context only, not a stability certificate.')

def paired_step(P,U,T,bits,oracle,mode,counters):
    s=AR.stepper(P,T,bits,oracle);v=AR.stepper(U,T,bits,oracle)
    def run(t,y,h):
        outputs=[];errors=[]
        for f,w in ((s,y),(v,phys(y))):
            try:outputs.append(f(t,w,h));errors.append(None)
            except (ArithmeticError,ValueError,ZeroDivisionError)as e:outputs.append(None);errors.append((type(e).__name__,str(e)))
        counters[mode+'/attempts']+=1
        assert errors[0]==errors[1],(mode,'asymmetric arithmetic failure',errors)
        if errors[0] is not None:counters[mode+'/equalFailures']+=1;raise ArithmeticError(str(errors[0]))
        (a,b,g),(c,d,h0)=outputs
        assert phys(a)==tuple(map(Q,c)) and phys(b)==tuple(map(Q,d)) and g==h0,(mode,'binary covariance')
        counters[mode+'/exactDeltaOutputGuard']+=1;counters[mode+'/guardBad']+=int(g)
        return a,b,g
    return run

def normpair(a,b,floor=0.):
    z=AR.err(a,b);w=AR.err(phys(a),phys(b))
    assert 0.999999999999*w<=z<=M.SCALE*1.000000000001*w
    if z<=10*floor or w<=10*floor:
        if z==w==floor==0:return [0.,0.]
        return None
    return [z,w]
def component_certificate(a,b,floor,y):
    # All inputs are exact dyadic centers. The reference/step enclosure is in
    # the scaled infinity norm. Two times the positive binary64 upward-rounded
    # bound conservatively covers conversion/sum rounding in the receipt.
    radius=Q(0) if floor==0 else 2*Q(math.nextafter(floor,math.inf))
    e=tuple(Q(u)-Q(v)for u,v in zip(a,b));f=phys(e);z=phys(y)
    assert tuple(u/Q(v)for u,v in zip(e,y))==tuple(u/v for u,v in zip(f,z))
    return [[str(max(Q(0),abs(v)-radius)),str(abs(v)+radius)]for v in e]

def cov_local(P,U,m,T,refs,S,primary):
    H=Q(m['h']);R={(r['state'],r['div']):r for r in refs['local']};records=[];fail=[];counter=Counter()
    frozen={(r['method'],r['state'],r['div']):r for r in primary['observations']}
    with G.context(precision=HI):
        for i,s in enumerate(m['states']):
            y=tuple(map(Q,s))
            for name,meta in S.items():
                Z=T[name];HIstep=paired_step(P,U,AR.qt(Z['rounded'][str(HI)]),HI,False,'local/intended',counter)
                ts={q:AR.qt(Z['rounded'][str(q)])for q in BITS}
                steps={q:(paired_step(P,U,ts[q],HI,False,'local/roundedHI'+str(q),counter),
                          paired_step(P,U,ts[q],q,False,'local/native'+str(q),counter),
                          paired_step(P,U,ts[q],q,True,'local/oracle'+str(q),counter))for q in BITS}
                for d in (1,2,4):
                    h=H/d;ref=R[i,d];truth=tuple(map(Q,ref['endpoint']));delta=tuple(G.mpfr(a)-G.mpfr(b)for a,b in zip(truth,y))
                    try:hi,hy,g=HIstep(0,y,h)
                    except ArithmeticError as e:fail.append([name,i,d,'intended',str(e)]);continue
                    old=frozen.get((name,i,d));r=dict(method=name,state=i,div=d,formats={},certificates={})
                    if old is not None:
                        assert not g
                        p=normpair(hi,delta,old['truthRadius']+old['exactStepDifferenceBound'])
                        if p is not None:
                            assert p[0]==old['truncation'];r['truncation']=p
                            r['certificates']['truncation/intended']=component_certificate(hi,tuple(a-b for a,b in zip(truth,y)),old['truthRadius']+old['exactStepDifferenceBound'],y)
                    for q in BITS:
                        a,b,c=steps[q];ys=AR.qstate(y,q);assert ys==y
                        try:
                            co,cy,ga=a(0,ys,h);lo,ly,gb=b(0,ys,h);oo,oy,gc=c(0,ys,h)
                        except ArithmeticError as e:fail.append([name,i,d,q,str(e)]);continue
                        if old is None or str(q)not in old['formats']:continue
                        assert not ga and not gb
                        e=old['formats'][str(q)];floor=e['roundedExactStepDifferenceBound'];f0=old['exactStepDifferenceBound'];f1=old['truthRadius']
                        v=dict(coefficient=normpair(co,hi,floor+f0),arithmetic=normpair(lo,co,floor),totalIncrement=normpair(lo,delta,f1),
                               storedTotal=normpair(ly,truth,f1),storedArithmetic=normpair(ly,tuple(G.mpfr(a)+b for a,b in zip(y,co)),floor),
                               oracleArithmetic=normpair(oo,co,floor)if not gc else None,
                               massIncrementDrift=float(abs(mass(lo))),massStoredDrift=float(abs(mass(ly)-mass(y))))
                        trueDelta=tuple(a-b for a,b in zip(truth,y))
                        certData=dict(coefficient=(co,hi,floor+f0),arithmetic=(lo,co,floor),totalIncrement=(lo,trueDelta,f1),storedTotal=(ly,truth,f1),
                            storedArithmetic=(ly,tuple(Q(a)+Q(b)for a,b in zip(y,co)),floor),oracleArithmetic=(oo,co,floor))
                        for k in ('coefficient','arithmetic','totalIncrement','storedTotal','storedArithmetic','oracleArithmetic'):
                            if v[k] is not None:
                                assert v[k][0]==e[k],(name,q,k,v[k][0],e[k])
                                r['certificates'][k+'/'+str(q)]=component_certificate(*certData[k],y)
                        r['formats'][str(q)]=v
                    if old is not None:records.append(r)
    return dict(id=m['id'],pairs=records,counts=dict(sorted(counter.items())),pairedFailures=fail)

def cov_global(P,U,m,T,refs,S,primary):
    H=Q(m['h']);y=tuple(map(Q,m['states'][0]));truth=tuple(map(Q,refs['globalReference']['endpoint']))
    records=[];fail=[];counter=Counter();frozen={(r['method'],r['div']):r for r in primary['observations']}
    with G.context(precision=HI):
        for name,meta in S.items():
            Z=T[name];a=paired_step(P,U,AR.qt(Z['rounded'][str(HI)]),HI,False,'global/intended',counter);ts={q:AR.qt(Z['rounded'][str(q)])for q in BITS}
            steps={q:(paired_step(P,U,ts[q],HI,False,'global/roundedHI'+str(q),counter),
                      paired_step(P,U,ts[q],q,False,'global/native'+str(q),counter))for q in BITS}
            for d in (1,2):
                h=H/d;n=8*d;old=frozen.get((name,d));r=dict(method=name,div=d,formats={},certificates={})
                try:hi,gh=AR.traj(a,y,h,n)
                except ArithmeticError as e:fail.append([name,d,'intended',str(e)]);continue
                if old is not None:
                    assert not gh;q=normpair(hi,truth,old['truthRadius']+old['exactStepDifferenceBound'])
                    if q is not None:
                        assert q[0]==old['truncation'];r['truncation']=q
                        r['certificates']['truncation/intended']=component_certificate(hi,truth,old['truthRadius']+old['exactStepDifferenceBound'],y)
                for q,(a0,b0)in steps.items():
                    try:co,ga=AR.traj(a0,y,h,n);lo,gb=AR.traj(b0,y,h,n)
                    except ArithmeticError as e:fail.append([name,d,q,str(e)]);continue
                    if old is None or str(q)not in old['formats']:continue
                    assert not ga and not gb;e=old['formats'][str(q)];floor=e['roundedExactStepDifferenceBound']
                    v=dict(coefficient=normpair(co,hi,floor+old['exactStepDifferenceBound']),arithmetic=normpair(lo,co,floor),
                           total=normpair(lo,truth,old['truthRadius']),massStoredDrift=float(abs(mass(lo)-mass(y))))
                    certData=dict(coefficient=(co,hi,floor+old['exactStepDifferenceBound']),arithmetic=(lo,co,floor),total=(lo,truth,old['truthRadius']))
                    for k in ('coefficient','arithmetic','total'):
                        if v[k] is not None:
                            assert v[k][0]==e[k],(name,q,k,v[k][0],e[k])
                            r['certificates'][k+'/'+str(q)]=component_certificate(*certData[k],y)
                    r['formats'][str(q)]=v
                if old is not None:records.append(r)
    return dict(id=m['id'],pairs=records,counts=dict(sorted(counter.items())),pairedFailures=fail)

def stats(v):
    if not v:return None
    return dict(n=len(v),min=min(v),median=statistics.median(v),max=max(v))
def component_summary(B,S):
    # A sign-changing difference of squared component errors is necessary and
    # sufficient for a strict ranking reversal under some positive diagonal
    # rescaling. Here we certify both signs, or componentwise dominance, with
    # interval bounds; unresolved comparisons are never treated as dominance.
    cases=defaultdict(list);weights=(Q(1),Q(1,M.SCALE),Q(1));counts=defaultdict(Counter);best={};best2={}
    for r in B['pairs']:
        name=r['method'];p=S[name]['order'];f=S[name]['family'];i=r.get('state',0);d=r['div']
        for k,cert in r['certificates'].items():
            z=tuple(tuple(map(Q,v))for v in cert)
            def n2(w):return tuple(sum((a[j]*x)**2 for a,x in zip(z,w))/3 for j in (0,1))
            cases[p,k,i,d].append((name,f,z,n2((Q(1),)*3),n2(weights)))
    for (p,k,i,d),rs in cases.items():
        row=counts[str(p)+'/'+k]
        for (a,f,z,s,t),(b,g,w,u,v)in combinations(rs,2):
            if f==g:continue
            row['comparisons']+=1
            less=[x[1]<y[0]for x,y in zip(z,w)];more=[y[1]<x[0]for x,y in zip(z,w)]
            if any(less) and any(more):row['certifiedIncomparable']+=1
            elif (any(less) and all(x[1]<=y[0]for x,y in zip(z,w)))or(any(more) and all(y[1]<=x[0]for x,y in zip(z,w))):row['certifiedDominance']+=1
            else:row['unresolved']+=1
            if s[1]<u[0] and v[1]<t[0] and s[1]>0 and v[1]>0:sa,sb,ta,tb=s,u,t,v
            elif u[1]<s[0] and t[1]<v[0] and u[1]>0 and t[1]>0:a,b=b,a;sa,sb,ta,tb=u,s,v,t
            else:continue
            assert any(less) and any(more)
            row['certifiedReversal']+=1
            r2=min(sb[0]/sa[1],ta[0]/tb[1])
            if k not in best2 or r2>best2[k]:
                best2[k]=r2
                def rr(x):return [math.sqrt(float(a))for a in x]
                bound=int(G.isqrt(G.mpz(G.floor(r2*10**6))))
                best[k]=dict(order=p,state=i,div=d,scaledWinner=a,physicalWinner=b,ratioLowerTimes1000=bound,scaledRMS=[rr(sa),rr(sb)],physicalRMS=[rr(ta),rr(tb)])
    return dict(rows={k:dict(v)for k,v in sorted(counts.items())},strongestCertifiedReversal=best,
                 exactInitialRelativeMetricChecks=sum(len(r['certificates'])for r in B['pairs']))

def summarize_cov(B,S):
    # The two absolute norms use the SAME physical numerical error vector.
    # Only the chosen metric changes, no different physical trajectory.
    groups=defaultdict(list);ranks=defaultdict(lambda:defaultdict(list));rows=defaultdict(list);massRows=defaultdict(list)
    for r in B['pairs']:
        p=S[r['method']]['order'];f=S[r['method']]['family'];i=r.get('state',0);d=r['div']
        for k,q,z in [('truncation','intended',r.get('truncation'))]+[(k,q,v)for q,e in r['formats'].items()for k,v in e.items()if not k.startswith('mass')]:
            if z is None:continue
            rows[p,k,q,i,d].append((f,*z))
            if z[1]>0:groups[k,q,i].append(z[0]/z[1])
        for q,e in r['formats'].items():
            for k,z in e.items():
                if k.startswith('mass'):massRows[k,q,i].append(z)
    for (p,k,q,i,d),rs in rows.items():
        for (f,a,b),(g,c,e)in combinations(rs,2):
            if f==g or a==c or b==e:continue
            ranks[p,k,q][tuple(sorted((f,g)))].append(float((a<c)==(b<e)))
    return dict(records=len(B['pairs']),formatRecords=sum(len(r['formats'])for r in B['pairs']),counts=B['counts'],pairedFailures=B['pairedFailures'],
                scaledToPhysicalNorm={f'{k}/{q}/{i}':stats(v)for (k,q,i),v in sorted(groups.items())},
                rankConcordance={f'{p}/{k}/{q}':dict(mean=statistics.mean(statistics.mean(x)for x in v.values()),familyPairs=len(v),comparisons=sum(map(len,v.values())))for (p,k,q),v in sorted(ranks.items())if v},
                massDrift={f'{k}/{q}/{i}':stats(v)for (k,q,i),v in sorted(massRows.items())},componentOrder=component_summary(B,S),rawSHA256=AR.digest(B))

def covariance_receipt(cov):
    ans=dict(scale=M.SCALE,summarySHA256=AR.digest(cov))
    for scope in ('local','global_'):
        w=cov[scope];A=defaultdict(list);B=defaultdict(list)
        for key,v in w['scaledToPhysicalNorm'].items():A[key.rsplit('/',1)[0]].append(v)
        for key,v in w['rankConcordance'].items():
            p,k,q=key.split('/');B[k+'/'+q].append((int(p),v['mean']))
        cs=w['componentOrder'];groups=defaultdict(Counter);best={}
        for key,row in cs['rows'].items():groups[key.split('/',1)[1]].update(row)
        for k,v in cs['strongestCertifiedReversal'].items():
            typ,q=k.split('/')
            if typ not in best or v['ratioLowerTimes1000']>best[typ]['ratioLowerTimes1000']:best[typ]=dict(v,precision=q)
        ans[scope]=dict(componentOrder=dict(byChannel={k:dict(v)for k,v in sorted(groups.items())},strongestCertifiedReversalPerChannel=best,
                       exactInitialRelativeMetricChecks=cs['exactInitialRelativeMetricChecks']),records=w['records'],formatRecords=w['formatRecords'],counts=w['counts'],pairedFailures=w['pairedFailures'],
             scaledToPhysicalMinMedianOfStateMediansMax={k:[min(x['min']for x in v),statistics.median(x['median']for x in v),max(x['max']for x in v)]for k,v in sorted(A.items())},
             orderRankConcordanceRange={k:[min(x[1]for x in v),max(x[1]for x in v)]for k,v in sorted(B.items())},rawSHA256=w['rawSHA256'])
    return ans

def trace_guards(P,T,bits,y,h):
    A,b=T
    with G.context(precision=bits):
        F=G.mpfr;z=F(0);h=F(h);y=tuple(map(F,y));K=[];viol=[]
        f=P.evaluator(F)
        for i,row in enumerate(A):
            # Exact same ordering and zero skip as the primary stepper.
            row=tuple((j,F(v))for j,v in enumerate(row)if v)
            s=[z]*P.d
            for j,v in row:s=[a+v*x for a,x in zip(s,K[j])]
            Y=tuple(a+h*b for a,b in zip(y,s)) if row else y
            if not P.guard(Y):viol.append([i,[str(Q(x))for x in Y]])
            c=sum((v for j,v in row),z);K.append(f(h*c,Y))
        s=[z]*P.d
        for j,v in enumerate(b):
            if v:s=[a+F(v)*x for a,x in zip(s,K[j])]
        Y=tuple(a+h*b for a,b in zip(y,s))
        if not P.guard(Y):viol.append(['output',[str(Q(x))for x in Y]])
        return dict(firstViolation=viol[0]if viol else None,violationCount=len(viol))

def guard_diagnostics(m,T,primary):
    P=Program(m);out=[]
    for name,i,d,q,reason in primary['failures']:
        if reason!='stage/domain guard'or q=='intended':continue
        y=tuple(map(Q,m['states'][i]));h=Q(m['h'])/d;q=int(q)
        Z=T[name];u=AR.qt(Z['rounded'][str(HI)]);v=AR.qt(Z['rounded'][str(q)])
        a=trace_guards(P,u,HI,y,h);b=trace_guards(P,v,HI,y,h);c=trace_guards(P,v,q,y,h)
        assert a['violationCount']==0 and (b['violationCount'] or c['violationCount'])
        # The rounded-coefficient output sign is an exact interval statement,
        # not inferred merely from a 320-bit approximation.
        ctx.prec=448;Y=tuple(map(cv,y))
        def output_sign(tab):
            z=AR.ball_step(P,AR.bt(tab),Y,cv(h),arb(0))
            v=[x+w for x,w in zip(Y,z)];sign=[1 if w>0 else -1 if w<0 else 0 for w in v]
            assert all(sign),('unresolved positivity sign',name,d,q)
            return sign
        a['outputSignCertified']=output_sign(Z['intervals'])
        b['outputSignCertified']=output_sign(Z['rounded'][str(q)])
        assert a['outputSignCertified']==[1,1,1]
        assert (any(x<0 for x in b['outputSignCertified'])==bool(b['violationCount'])) and (not b['violationCount'] or b['firstViolation'][0]=='output')
        out.append(dict(method=name,state=i,div=d,bits=q,intended=a,coefficientOnly=b,native=c))
    return out

def main():
    a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');o=a.parse_args()
    source=o.source.resolve()/'erk-accuracy-memory-electrodiffusion-holdout';S={m['id']:m for m in AP.read(source/'methods.json')};T={m['id']:m for m in AP.read(source/'format-tables.json.gz')}
    catalog=M.generate();models=[m for m in catalog if m['primary']];refs=[]
    for m in models:
        t=time.monotonic();r=AP.refs_one(m);refs.append(r)
        print('REFERENCE',m['id'],max(float(Q(x['radiusUpper']))for x in r['local']),float(Q(r['globalReference']['radiusUpper'])),r['localSegments'],len(r['globalReference']['certificates']),round(time.monotonic()-t,2),flush=True)
    R={r['id']:r for r in refs};refReceipt=dict(checks=check_refs(catalog,refs),catalogSHA256=AR.digest(catalog),referenceSHA256=AR.digest(refs),
        coverage=[dict(id=r['id'],localEndpoints=len(r['local']),localSegments=r['localSegments'],globalSegments=len(r['globalReference']['certificates']),
                 maxLocalRadius=max(float(Q(x['radiusUpper']))for x in r['local']),globalRadius=float(Q(r['globalReference']['radiusUpper'])),maxDOP853=r['maxDOP853RMS'])for r in refs])
    print('REFERENCE_RECEIPT',json.dumps(refReceipt,separators=(',',':'),allow_nan=False),flush=True)
    local=[];glob=[]
    for m in models:
        t=time.monotonic();p=Program(m);local.append(AR.local_one(p,m,T,R[p.key],S));glob.append(AR.global_one(p,m,T,R[p.key],S))
        print('MODEL_SECONDS',m['id'],round(time.monotonic()-t,2),flush=True)
    summary=AR.analyze(local,glob,S,T,source);print('PRIMARY_FAILURES',json.dumps([[b['id'],b['failures'],b.get('oracleFailures',[])]for b in local+glob],separators=(',',':')),flush=True)
    print('PRIMARY',json.dumps(AR.compact(summary),separators=(',',':'),allow_nan=False),flush=True)
    m=catalog[0];P=Program(m);U=Program(catalog[1]);cl=cov_local(P,U,m,T,R[P.key],S,local[0]);cg=cov_global(P,U,m,T,R[P.key],S,glob[0])
    cov=dict(local=summarize_cov(cl,S),global_=summarize_cov(cg,S),scale=M.SCALE)
    receipt=covariance_receipt(cov);diag=guard_diagnostics(m,T,local[0])
    print('COVARIANCE_RECEIPT',json.dumps(receipt,separators=(',',':'),allow_nan=False),flush=True)
    print('GUARD_DIAGNOSTICS',json.dumps(diag,separators=(',',':'),allow_nan=False),flush=True)
    if o.write:
        AP.dump(BASE/'catalog.json',catalog);AP.dump(BASE/'references.json.gz',refs);AP.dump(BASE/'reference-receipt.json',refReceipt)
        AP.dump(BASE/'local-observations.json.gz',local);AP.dump(BASE/'global-observations.json.gz',glob);AP.dump(BASE/'summary.json.gz',summary)
        AP.dump(BASE/'covariance-local.json.gz',cl);AP.dump(BASE/'covariance-global.json.gz',cg);AP.dump(BASE/'covariance-summary.json',cov);AP.dump(BASE/'covariance-receipt.json',receipt);AP.dump(BASE/'guard-diagnostics.json',diag)
if __name__=='__main__':main()
