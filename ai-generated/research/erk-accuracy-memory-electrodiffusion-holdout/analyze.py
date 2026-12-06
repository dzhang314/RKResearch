#!/usr/bin/env python3
"""No-fit same-order, different-pedigree pair comparison."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import math,statistics,json
from program import read,dump,BASE,Q
BITS=(11,24,53,113)

def mean(a):return sum(a)/len(a)if a else None

def med(a):return statistics.median(a)if a else None

def comp(x,y):return (x>y)-(x<y)

def metrics(kind):
    if kind in ('local-truncation','global-truncation'):
        a=['conventionalL2','relativeL2','relativeMax','chainMagnitude']
        if kind=='local-truncation':a+=['principal','twoGrade']
        return a
    if kind=='coefficient':return ['leadingGradeMagnitude','signedLeak3']
    if kind in ('arithmetic','oracleArithmetic','storedArithmetic','global-arithmetic','physicalArithmetic','physicalStoredArithmetic'):return ['K0','Kcontext','sumAbsB'] if not kind.startswith('global') else ['K0','sumAbsB']
    raise KeyError(kind)

def score(kind,sc,m,r,q):
    fm=m['format'].get(str(q),{})
    if sc=='conventionalL2':return m['conventionalNorms']['L2']
    if sc=='relativeL2':return m['relativeNorms']['L2']
    if sc=='relativeMax':return m['relativeNorms']['Linf']
    if sc=='chainMagnitude':return (m['linearOrder'],m['chainRelative'])
    if sc in ('principal','twoGrade'):return r.get(sc)
    if sc=='leadingGradeMagnitude':return (-fm['leadingGrade'],fm['leadingMagnitude'])
    if sc=='signedLeak3':return r['formats'][str(q)].get(sc)
    if sc=='K0':return fm['K0']
    if sc=='Kcontext':return r['formats'][str(q)].get('Kcontext')
    if sc=='sumAbsB':return fm['sumAbsB']
    raise KeyError(sc)

def truth(kind,r,q):
    if kind in ('local-truncation','global-truncation'):return r['truncation']
    if kind=='global-arithmetic':return r['formats'][str(q)]['arithmetic']
    return r['formats'][str(q)][kind]

# A bucket is one mechanism and one unordered pair of construction families.
# Every bucket contains all nested states/steps/formats and constituent formula
# pairs. Average rows within it before weighting each family pair and model equally.
def compare(kind,data,S,order,bits=None):
    qs=(None,)if kind in ('local-truncation','global-truncation') else ((bits,)if bits else BITS)
    allB={sc:defaultdict(list)for sc in metrics(kind)};counts=Counter();formPairs=set();familyPairs=set()
    for block in data:
        cases=defaultdict(list)
        for r in block['observations']:
            m=S[r['method']]
            if m['order']!=order:continue
            for q in qs:
                if q is not None and str(q)not in r['formats']:continue
                if kind.startswith('physical') and kind not in r['formats'][str(q)]:continue
                cases[(r.get('state',0),r['div'],q)].append((m,r))
        for (_,_,q),rows in cases.items():
            # Family pair explicit ordering to make log ratio orientation deterministic.
            rows=sorted(rows,key=lambda x:(x[0]['family'],x[0]['id']))
            for (m,a),(n,b) in combinations(rows,2):
                if m['family']==n['family']:continue
                t1,t2=truth(kind,a,q),truth(kind,b,q)
                key=(block['id'],m['family'],n['family']);counts['rows']+=1
                formPairs.add((m['id'],n['id']));familyPairs.add((m['family'],n['family']))
                ranked=t1!=t2;logok=t1>0 and t2>0;z=math.log2(t1/t2)if logok else None
                for sc in allB:
                    x,y=score(kind,sc,m,a,q),score(kind,sc,n,b,q)
                    predRank=None;px=py=None
                    if x is not None and y is not None:
                        if isinstance(x,tuple):
                            # Higher linear order improves asymptotic chain ranking;
                            # grade score stores minus affected grade already.
                            if sc=='chainMagnitude':xp=(-x[0],x[1]);yp=(-y[0],y[1])
                            else:xp=x;yp=y
                            predRank=comp(xp,yp)
                            if x[0]==y[0]:px,py=x[1],y[1]
                        else:predRank=comp(x,y);px,py=x,y
                    rank=None if not ranked or predRank is None else (0.5 if not predRank else float(predRank==comp(t1,t2)))
                    v=math.log2(px/py)if logok and px is not None and py is not None and px>0 and py>0 else None
                    allB[sc][key].append((z,v,rank,ranked,logok))
    def bucket(vals):
        ok=[(z,v)for z,v,_,_,_ in vals if z is not None and v is not None];rk=[r for _,_,r,_,_ in vals if r is not None]
        nlog=sum(a for *_,a in vals);nrank=sum(a for _,_,_,a,_ in vals)
        return dict(sse=mean([(z-v)**2 for z,v in ok]),den=mean([z*z for z,v in ok]),rank=mean(rk),
           magnitudeCoverage=len(ok)/nlog if nlog else None,rankCoverage=len(rk)/nrank if nrank else None,rows=len(vals))
    def pool(vals):
        # Average each field over available buckets, preserving coverage separately.
        def get(k):return mean([a[k]for a in vals if a[k]is not None])
        s,d=get('sse'),get('den');return dict(skill=1-s/d if s is not None and d else None,rank=get('rank'),
           magnitudeCoverage=get('magnitudeCoverage'),rankCoverage=get('rankCoverage'),sse=s,den=d)
    result={}
    for sc,B in allB.items():
        by=defaultdict(list);family=defaultdict(list)
        for k,v in B.items():
            b=bucket(v);by[k[0]].append(b);family[k[1:]].append(b)
        model={k:pool(v)for k,v in by.items()};overall=pool(list(model.values()))
        # Leave one mechanism out; aggregate using the same equal model weights.
        loo=[pool([v for k,v in model.items()if k!=i])['skill']for i in model]if len(model)>1 else []
        loo=[x for x in loo if x is not None]
        result[sc]=dict(**overall,leaveModelSkillRange=[min(loo),max(loo)]if loo else None,perModel=model)
    return dict(order=order,bits=bits,formulaPairs=len(formPairs),familyPairs=len(familyPairs),comparisonRows=counts['rows'],scores=result)


def dominance(local,S):
    a=defaultdict(lambda:defaultdict(list))
    for b in local:
        for r in b['observations']:
            p=S[r['method']]['order']
            for q,e in r['formats'].items():
                # Nested record proportions, not independent observations.
                a[(p,int(q))][b['id']].append((r['truncation'],e['coefficient'],e['arithmetic'],e['input'],e['totalIncrement']))
    out={}
    for (p,q),models in a.items():
        def props(v):
            return dict(arithmeticExceedsTrunc=mean([r[2]>r[0]for r in v]),coefficientExceedsTrunc=mean([r[1]>r[0]for r in v]),
               inputExceedsTrunc=mean([r[3]>r[0]for r in v]),medianCoeffOverTrunc=med([r[1]/r[0]for r in v]),medianArithOverTrunc=med([r[2]/r[0]for r in v]))
        pp=[props(v)for v in models.values()];out[f'{p}/{q}']={k:mean([x[k]for x in pp])for k in pp[0]};out[f'{p}/{q}']['records']=sum(map(len,models.values()))
    return out

if __name__=='__main__':
    local=read(BASE/'local-observations.json.gz');glob=read(BASE/'global-observations.json.gz');S={r['id']:r for r in read(BASE/'methods.json')}
    # |b|_1 on the literal rounded tableau, not its exact intended surrogate.
    for t in read(BASE/'format-tables.json.gz'):
        for q in BITS:S[t['id']]['format'][str(q)]['sumAbsB']=float(sum(abs(Q(x))for x in t['rounded'][str(q)][1]))
    # Join an alternate natural RHS arithmetic expression onto the frozen
    # local records without changing the intended/reference data.
    phys=read(BASE/'physical-rhs-observations.json.gz')
    px={(b['id'],r['method'],r['state'],r['div'],str(r['bits'])):r for b in phys for r in b['observations']}
    ratios=defaultdict(list)
    for b in local:
        for r in b['observations']:
            for q,e in r['formats'].items():
                p=px.get((b['id'],r['method'],r['state'],r['div'],q))
                if p is not None:
                    assert p['expandedArithmetic']==e['arithmetic']
                    e['physicalArithmetic']=p['physicalArithmetic'];e['physicalStoredArithmetic']=p['physicalStoredArithmetic']
                    if e['arithmetic']>0 and p['physicalArithmetic']>0:ratios[(b['id'],q)].append(p['physicalArithmetic']/e['arithmetic'])
    orders=sorted({m['order']for m in S.values()});results={}
    for kind in ('local-truncation','global-truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic','global-arithmetic','physicalArithmetic','physicalStoredArithmetic'):
        data=glob if kind.startswith('global-') else local
        results[kind]=[compare(kind,data,S,p)for p in orders]
    results['coefficientByPrecision']={str(q):[compare('coefficient',local,S,p,bits=q)for p in orders]for q in BITS}
    results['dominance']=dominance(local,S)
    results['physicalRatioMedians']={a+'/'+q:med(v)for (a,q),v in ratios.items()}
    # Direct-vs-expanded arithmetic pair ordering, matched cases/pedigrees
    # and equal mechanism weights. Truth ties omitted.
    R=defaultdict(lambda:defaultdict(list))
    for block in local:
        cases=defaultdict(list)
        for r in block['observations']:
            for q,e in r['formats'].items():
                if 'physicalArithmetic'in e:cases[(S[r['method']]['order'],r['state'],r['div'],q)].append(r)
        for (p,_,_,q),rs in cases.items():
            for a,b in combinations(rs,2):
                fa,fb=S[a['method']]['family'],S[b['method']]['family']
                if fa==fb:continue
                x,y=a['formats'][q],b['formats'][q]
                e=comp(x['arithmetic'],y['arithmetic']);f=comp(x['physicalArithmetic'],y['physicalArithmetic'])
                if e and f:R[p][(block['id'],tuple(sorted([fa,fb])))].append(float(e==f))
    results['rhsExpressionRankingConcordance']={}
    for p,B in R.items():
        by=defaultdict(list)
        for (m,_),v in B.items():by[m].append(mean(v))
        results['rhsExpressionRankingConcordance'][str(p)]=mean([mean(v)for v in by.values()])
    results['coverage']=dict(models=len(local),localRecords=sum(len(b['observations'])for b in local),localFormatRecords=sum(len(r['formats'])for b in local for r in b['observations']),
       localFailures=sum(len(b['failures'])for b in local),globalRecords=sum(len(b['observations'])for b in glob),globalFormatRecords=sum(len(r['formats'])for b in glob for r in b['observations']),globalFailures=sum(len(b['failures'])for b in glob),
       signedLowerComponents=sum(b['signedLowerComponentsChecked']for b in local),maxExactIntendedStepBound=max(b['maxExactIntendedStepBound']for b in local),
       minLocalTruthSeparation=min(b['minTruncationToTruthRadius']for b in local),minGlobalTruthSeparation=min(b['minTruncationToTruthRadius']for b in glob),tableauCount=len(S),familiesByOrder={str(p):len({m['family']for m in S.values()if m['order']==p})for p in orders},
       physicalRHSRecords=len(px),physicalRHSFailures=sum(len(b['failures'])for b in phys),maxHighPrecisionPhysicalRHSDifference=max(b['maxHighPrecisionFormulaDifference']for b in phys))
    dump(BASE/'summary.json.gz',results)
    print('coverage',results['coverage'])
    for kind in ('local-truncation','global-truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic','global-arithmetic','physicalArithmetic','physicalStoredArithmetic'):
        print('\n',kind)
        for v in results[kind]:print(v['order'],v['familyPairs'],{sc:(round(r['skill'],4)if r['skill']is not None else None,round(r['rank'],4)if r['rank']is not None else None)for sc,r in v['scores'].items()})
