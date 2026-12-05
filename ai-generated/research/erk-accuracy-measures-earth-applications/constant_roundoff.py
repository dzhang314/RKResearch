"""Fixed-implementation binary constant-field experiment. Does output accumulation explain arithmetic error?
Direct Butcher, separately rounded products, stage order as stored, start sum at zero, no FMA.
Compare exact rounded-tableau dot product to rounded output, NOT to b·1=1 (quantization is separate).
"""
import argparse,sys,json,gzip,math,time,statistics as st,itertools,hashlib,random
from collections import defaultdict
from pathlib import Path
import numpy as np
import gmpy2 as G
from earth_atlas import S as earth
p=argparse.ArgumentParser()
p.add_argument('--table-dir',type=Path,required=True);p.add_argument('--earth',type=Path,required=True);p.add_argument('--other-dir',type=Path);p.add_argument('--draws',type=int,default=8192);p.add_argument('--output',type=Path);args=p.parse_args()
sys.path.insert(0,str(args.table_dir.resolve()));import tables as T
def sample(q,sample,seed):
    a=1<<(q-1)
    if a<=sample:return list(range(a,a*2))
    rng=random.Random(seed+q);return rng.sample(range(a,a*2),sample)
def scores(tab,q,draws,seed):
    # Select base-2 significands x=k*2^(1-q) from the full q-bit lattice.
    # The q-bit products, additions, and optional signs are all unambiguously RNE.
    # For x and all the prefixes, powers of two are exact outside overflow/subnormal issues.
    A,b0=tab;bx=[b for b in b0 if b]
    csum=[sum(bx[:j+1]) for j in range(len(bx))]
    with G.context(precision=q):
        b=[G.mpfr(v) for v in bx];den=G.mpfr(1<<(q-1));xx=[G.mpfr(v)/den for v in sample(q,draws,seed)]
        run=[sum((a*x for a in b),G.mpfr(0)) for x in xx]
    with G.context(precision=3*q+192):
        true=sum(map(G.mpq,b));base=[float((v-G.mpfr(true)*x)*den/x) for x,v in zip(xx,run)]
    rms=math.sqrt(st.mean(v*v for v in base));peak=max(map(abs,base));a=np.asarray(base)
    def rmsrat(ss):return math.sqrt(sum(float(a)**2 for a in ss))
    return dict(constantRMS=rms,constantSupOrSampleMax=peak,constantAbsoluteMean=float(np.mean(abs(a))),sumB=float(sum(abs(b) for b in bx)),bL2=rmsrat(bx),prefixL2=rmsrat(csum[1:]),dotMajorant=rmsrat(list(bx)+list(csum[1:])),nonzeroWeights=len(bx))
tabs=T.load();ss={m:{q:scores(z['tab'],q,args.draws,44473) for q in (11,24,53)} for m,z in tabs.items()}
# Disjoint random-seed replica: numerical error diagnostic for mantissa integrations.
rep={m:{q:scores(z['tab'],q,args.draws,87718)['constantRMS'] for q in (24,53)} for m,z in tabs.items()};noeq=[abs(rep[m][q]/ss[m][q]['constantRMS']-1) for m in ss for q in (24,53) if ss[m][q]['constantRMS']]
def load(suite,z,nm):
    rec={s['id']:s for s in suite};ans=defaultdict(dict)
    for r in z['data']:
        k,m,q=r[:3];v=rec[k]
        if k in ('goodwin-wage-employment','ramanless-lossy-dimer'):continue
        ans[k][m,q]=r[7]
    return ans,{k:(nm,rec[k].get('broad_domain',rec[k]['domain']),rec[k]['subtype'],rec[k]['duplicate_group']) for k in ans}
vals,meta=load(earth,json.load(gzip.open(args.earth,'rt')),'earth')
if args.other_dir:
    s=args.other_dir;v2,m2=load(json.loads((s/'catalog.json').read_text()),json.load(gzip.open(s/'aggregates.json.gz','rt')),'other');vals.update(v2);meta.update(m2)
def he(rows,j=0):
    if not rows:return None
    if j==len(rows[0][0]):return st.mean(x[1] for x in rows)
    gr=defaultdict(list)
    for x in rows:gr[x[0][j]].append(x)
    return st.mean(he(x,j+1) for x in gr.values())
def test(p,group,sc,subset,ties,leaveF=None):
    methods=[m for m,r in tabs.items() if r['p']==p and (group=='all' or r['group']=='published') and r['family']!=leaveF];z=[]
    for k,c in meta.items():
        if subset not in ('both',c[0]):continue
        match=defaultdict(list);lg=defaultdict(list)
        for q in (11,24,53):
            for m,n in itertools.combinations(methods,2):
                fam=tuple(sorted([tabs[m]['family'],tabs[n]['family']]))
                if fam[0]==fam[1]:continue
                if ties and not (ss[m][q]['sumB']==1 and ss[n][q]['sumB']==1):continue
                a,b=vals[k][m,q],vals[k][n,q]
                if a==b:continue
                aa,bb=ss[m][q][sc],ss[n][q][sc]
                sign=lambda z:(z>0)-(z<0)
                match[(q,fam)].append((1+sign(a-b)*sign(aa-bb))/2)
                if min(a,b,aa,bb)>0:lg[(q,fam)].append(abs(math.log10(aa/bb)-math.log10(a/b)))
        if match:z.append((c,he([(kk,st.mean(v)) for kk,v in match.items()]), he([(kk,st.mean(v)) for kk,v in lg.items()]),sum(map(len,match.values()))))
    if not z:return None
    return {'concordance':he([(c,a) for c,a,b,n in z]),'log10RatioErrorPositive':he([(c,b) for c,a,b,n in z if b is not None]),'compoundPairs':sum(n for c,a,b,n in z)}
metrics=list(next(iter(ss.values()))[11]);res={'draws':args.draws,'relativeRmsReplicaMax':max(noeq),'scores':ss,'rank':{}}
for p in (5,6,7,8):
 for group in ('all','published'):
    if p>6 and group=='published':continue
    for cohort in ('unrestricted','positivePair'):
     for sub in sorted(set(c[0] for c in meta.values())|{'both'}):
        k='/'.join(map(str,[p,group,cohort,sub]));r={sc:test(p,group,sc,sub,cohort=='positivePair') for sc in metrics};res['rank'][k]=r
        if p==5 and group=='published':print(k,{sc:None if z is None else round(z['concordance'],3) for sc,z in r.items()},flush=True)
def clean(z):
    if isinstance(z,dict):return {k:clean(v) for k,v in z.items()}
    return float(f'{z:.10g}') if isinstance(z,(np.floating,float)) else z
if args.output:args.output.write_text(json.dumps(clean(res),allow_nan=False,sort_keys=True,indent=1)+'\n')
