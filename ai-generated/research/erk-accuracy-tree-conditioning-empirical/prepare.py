"""Resumable full-tree/spine sensitivity and exact coefficient-rounding profiles."""
import argparse,json,gzip,hashlib,sys,time,math
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--conditioning-source',type=Path)
P.add_argument('--cache',type=Path,default=Path('cache'));P.add_argument('--only',nargs='*')
a=P.parse_args();R=a.repo;S=a.conditioning_source or R/'erk-accuracy-canonical-conditioning-empirical'
for q in (S,R/'erk-accuracy-external-exact-high-orders',R/'erk-accuracy-scalar-minimax-profile'):sys.path.insert(0,str(q))
from tree_ad import *
from catalog import catalog,load_file
from conditioning import Domain,quotient
ctx.prec=448
T,inputs=catalog(R);W=load_file(S/'conditioning-scores.json.gz')
assert set(T)==set(W)
for f in ('catalog.py','conditioning.py','conditioning-scores.json.gz','input-hashes.json'):
    inputs['erk-accuracy-canonical-conditioning-empirical/'+f]=hashlib.sha256((S/f).read_bytes()).hexdigest()
for f in ('erk-accuracy-scalar-minimax-profile/scalar_profile.py','erk-full-tree-relative-conditioning/README.md','erk-full-tree-relative-conditioning/verify.py'):
    inputs[f]=hashlib.sha256((R/f).read_bytes()).hexdigest()
a.cache.mkdir(parents=True,exist_ok=True)
version=hashlib.sha256(Path(__file__).read_bytes()+Path('tree_ad.py').read_bytes()+json.dumps(inputs,sort_keys=True).encode()).hexdigest()
def gzipwrite(p,x):
    with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def summary_formats(U,p):
    v={}
    for q in ('11','24','53'):
        G=[r['formats'][q]for r in U['grades']]
        pos=[i+1 for i,r in enumerate(G)if Q(r['relativeMax'][1])>0];defn=[i+1 for i,r in enumerate(G)if Q(r['relativeMax'][0])>0]
        j=pos[0]if pos else None;k=defn[0]if defn else None
        v[q]={'firstPossibleGrade':j,'firstDefiniteGrade':k,
              'leadingConventionalMax':G[j-1]['conventionalMax']if j is not None and j==k else None,
              'leadingRelativeMax':G[j-1]['relativeMax']if j is not None and j==k else None,
              'maxRelativeLeakageThroughP':[str(max(Q(r['relativeMax'][i])for r in G[:p]))for i in (0,1)],
              'maxRelativeLeakageThroughP1':[str(max(Q(r['relativeMax'][i])for r in G))for i in (0,1)],
              'relativeLeakageGrade1':G[0]['relativeMax'],
              'maxUtilization':[str(max(Q(r['relativeUtilization'][i])for r in G))for i in (0,1)]}
    return v
OUT={};alias={}
for k in sorted(T,key=lambda k:(k=='HeHuangQD4',k)):
    if a.only and k not in a.only:continue
    z=T[k];h=z['literalTableauHash'];t=time.monotonic();f=a.cache/(hashlib.sha256(k.encode()).hexdigest()[:20]+'.json.gz')
    if h in alias:
        row=OUT[alias[h]].copy();row.update(family=z['family'],group=z['group'],literalAliasOf=alias[h])
        OUT[k]=row;print(k,'literal identical tableau',alias[h],flush=True);continue
    alias[h]=k
    if f.exists():
        x=load_file(f)
        if x.get('version')==version and x.get('method')==k:OUT[k]=x['data'];print(k,'resumed cache',flush=True);continue
    ctx.prec=448;D=Domain(z);A=z['table'];B,red=quotient(D,A);assert red['canonicalCertified']
    p=z['order'];qtab={};U={}
    for q in (11,24,53):
        x,y,u=actual_round(D,A,q);qtab[q]=(x,y);U[str(q)]=u
    row={i:v for i,v in z.items()if i not in ('table','ring')}
    print('begin',k,p,'stages',len(A[1]),flush=True)
    X=grade_profile(D.numbers(A),p,qtab,W[k]['rawProfiles']['D1'],k,progress=(p>=10));row['raw']=X
    simp=('fullCp','fullCp1','spineCp','spineCp1','fullC3')
    if red['mergedStages']:
        C=grade_profile(D.numbers(B),p,None,W[k]['canonicalProfiles']['D1'],k+'/canonical')
        for x,y in zip(X['grades'],C['grades']):
            for m in ('relativeGradientMax','relativeSpineMax','conventionalGradientMax','conventionalGradientL1','absoluteTreeMassMax'):
                assert Q(y[m][0])<=Q(x[m][1]),('canonical dominance',k,m)
        row['canonical']={m:C[m]for m in simp};row['canonical']['grades']=[{m:r[m]for m in ('grade','relativeGradientMax','relativeSpineMax','conventionalGradientMax','conventionalGradientL1')}for r in C['grades']]
        row['canonicalInheritedByPruning']=False
    else:
        row['canonical']={m:X[m]for m in simp};row['canonicalInheritedByPruning']=True
    row['rounding']=summary_formats(X,p);row['unresolvedRoundEntries']=U
    row['reduction']=red;row['stages']=len(A[1])
    OUT[k]=row;gzipwrite(f,{'version':version,'method':k,'data':row});Domain.value.cache_clear()
    print(k,p,'C',float(Q(X['fullCp'][0])),'spine',float(Q(X['spineCp'][0])),'seconds',round(time.monotonic()-t,2),flush=True)
if not a.only:assert set(OUT)==set(T)
gzipwrite('cq-scores.json.gz',OUT)
Path('input-hashes.json').write_text(json.dumps(inputs,sort_keys=True,indent=1)+'\n')
