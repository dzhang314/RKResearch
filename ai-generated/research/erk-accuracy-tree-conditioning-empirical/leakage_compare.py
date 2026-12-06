"""No-fit prediction of exact realized factorial-relative coefficient leakage."""
import json,gzip,argparse,math,itertools,hashlib
from pathlib import Path
from collections import defaultdict,Counter
from statistics import median,mean
from scalar_profile import Q
P=argparse.ArgumentParser();P.add_argument('--conditioning-source',type=Path,required=True);a=P.parse_args()
def read(p):return json.load(gzip.open(p,'rt'))
C=read('cq-scores.json.gz');W=read(a.conditioning_source/'conditioning-scores.json.gz')
def mid(a):x,y=map(Q,a);return(x+y)/2
def sign(a,b):
 x,y=map(Q,a);u,v=map(Q,b);return 1 if x>v else(-1 if y<u else 0)
def family(k):
 f=C[k]['family'];return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def pair_k(p,named):
 names=[k for k,z in C.items()if z['order']==p and not z.get('literalAliasOf')and(not named or z['group'] not in ('extrapolation','internal-exact'))]
 pairs=defaultdict(list)
 for x,y in itertools.combinations(sorted(names),2):
  f=tuple(sorted((family(x),family(y))))
  if f[0]!=f[1]:pairs[f].append((x,y))
 return names,pairs
def metric(p,truth,score,named=False,exclude=None):
 N,P=pair_k(p,named)
 V=defaultdict(list);n=0;positive=ranked=0
 for fp,prs in P.items():
  if exclude and exclude in fp:continue
  for x,y in prs:
   n+=1
   t,u=truth(x),truth(y);s,v=score(x),score(y)
   dy=sign(t,u);dx=sign(s,v)
   Y=math.log2(float(mid(t)))-math.log2(float(mid(u)))if Q(t[0])>0 and Q(u[0])>0 else None
   X=math.log2(float(mid(s)))-math.log2(float(mid(v)))if Q(s[0])>0 and Q(v[0])>0 else None
   valid=Y is not None and X is not None
   rank=(1+dy*dx)/2 if dy else None
   positive+=valid;ranked+=rank is not None
   V[fp].append((Y*Y if valid else None,(Y-X)**2 if valid else None,rank,float(valid),float(rank is not None)))
 if not V:return None
 def avg(X):return mean(v for v in X if v is not None)if any(v is not None for v in X)else None
 Z=[tuple(avg([v[i]for v in L])for i in range(5))for L in V.values()]
 b,e,r,c,d=(avg([v[i]for v in Z])for i in range(5))
 return {'skill':1-e/b if b and e is not None else None,'rank':r,'finiteLogCoverage':c,'rankCoverage':d,
         'methods':len(N),'formulaPairs':n,'familyPairs':len(V),'positivePairs':positive,'rankPairs':ranked}
def raw(k,n):return C[k]['raw']['grades'][n-1]
def canonical(k,n):
 z=C[k];return raw(k,n)if z['canonicalInheritedByPruning']else z['canonical']['grades'][n-1]
PRED={
 'rawCp':lambda k:C[k]['raw']['fullCp'],'canonicalCp':lambda k:C[k]['canonical']['fullCp'],
 'rawSpineCp':lambda k:C[k]['raw']['spineCp'],'canonicalSpineCp':lambda k:C[k]['canonical']['spineCp'],
 'rawC3':lambda k:C[k]['raw']['fullC3'],'rawW1':lambda k:W[k]['raw']['W1'],
 'rawD1max':lambda k:W[k]['raw']['D1max'],'sumAbsB':lambda k:W[k]['raw']['sumAbsB']}
if __name__=='__main__':
    out={}
    for p in sorted(set(v['order']for v in C.values())):
        for q in ('11','24','53'):
            for named in (False,True):
                N,P=pair_k(p,named)
                if not P:continue
                truth=lambda k:C[k]['rounding'][q]['maxRelativeLeakageThroughP']
                Z={m:metric(p,truth,fn,named)for m,fn in PRED.items()}
                # Same-order whole-family exclusion; high-order small panels
                # explicitly may have no remaining comparison.
                if q=='53'and not named:
                    for m,fn in PRED.items():
                        L=[metric(p,truth,fn,named,exclude=f)for f in set(map(family,N))]
                        Z[m]['leaveFamilyOut']={v:[min(a),max(a)]if(a:=[r[v]for r in L if r and r[v]is not None])else None for v in ('skill','rank')}
                vals={}
                for n in range(1,p+1):
                    t=lambda k:raw(k,n)['formats'][q]['relativeMax']
                    F={'rawGrade':lambda k:raw(k,n)['relativeGradientMax'],
                       'canonicalGrade':lambda k:canonical(k,n)['relativeGradientMax'],
                       'rawSpineGrade':lambda k:raw(k,n)['relativeSpineMax'],
                       'canonicalSpineGrade':lambda k:canonical(k,n)['relativeSpineMax']}
                    vals[str(n)]={m:metric(p,t,fn,named)for m,fn in F.items()}
                out['/'.join(map(str,(p,q,'named'if named else'all')))]={'cumulative':Z,'grade':vals}
    # Robust finite-bound and compression summary, literal aliases omitted.
    M={k:v for k,v in C.items()if not v.get('literalAliasOf')}
    counts=Counter()
    for z in M.values():counts.update(z['raw']['finiteBoundReplay'])
    summary={'entries':len(C),'literalRepresentations':len(M),'finiteBoundChecks':dict(counts),'orders':{},'strictCanonicalCpReduction':[],
        'spineIdenticalEnclosureEntries':0,'spineProvenSmaller':0,'maxActualUtilization':[]}
    for k,z in M.items():
        x,y=z['raw']['fullCp'],z['raw']['spineCp']
        if x==y:summary['spineIdenticalEnclosureEntries']+=1
        if Q(y[1])<Q(x[0]):summary['spineProvenSmaller']+=1
        if Q(z['canonical']['fullCp'][1])<Q(x[0]):summary['strictCanonicalCpReduction'].append(k)
        for q in ('11','24','53'):
            v=z['rounding'][q]['maxUtilization'];summary['maxActualUtilization'].append((k,int(q),float(Q(v[0])),float(Q(v[1]))))
    summary['maxActualUtilization']=sorted(summary['maxActualUtilization'],key=lambda a:a[-1],reverse=True)[:10]
    for p in sorted(set(v['order']for v in M.values())):
        N=[k for k,z in M.items()if z['order']==p]
        s=[float(mid(M[k]['raw']['spineCp'])/mid(M[k]['raw']['fullCp']))for k in N]
        Z={'methods':len(N),'spineFullMedian':median(s),'spineFullMin':min(s),'formats':{}}
        for q in ('11','24','53'):
            vals=[float(mid(M[k]['rounding'][q]['maxRelativeLeakageThroughP'])/mid(M[k]['raw']['fullCp']))for k in N]
            Q0=[z['rounding'][q]['firstDefiniteGrade']for k,z in M.items()if k in N]
            Z['formats'][q]={'realizedMaxOverCpMedian':median(vals),'range':[min(vals),max(vals)],
                              'leadingGrades':dict(Counter(str(v)for v in Q0))}
        summary['orders'][str(p)]=Z
    with gzip.GzipFile('exact-leakage-comparison.json.gz','wb',mtime=0)as f:f.write(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
    Path('exact-leakage-summary.json').write_text(json.dumps(summary,sort_keys=True,indent=1,allow_nan=False)+'\n')
    print(json.dumps(summary,indent=1,sort_keys=True))
    for k,z in out.items():
        p,q,mode=k.split('/')
        if q=='53'and mode=='all':
            print(k,{m:[r['skill'],r['rank']]for m,r in z['cumulative'].items()})
