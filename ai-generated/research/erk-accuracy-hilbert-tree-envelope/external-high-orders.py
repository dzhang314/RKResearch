"""No-fit Hilbert lower-norm comparison on the frozen exact p6–9 study."""
import json,gzip,math,itertools,sys
from pathlib import Path
from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from tree_norm import tree_data,defects,hilbert_groups
B=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'erk-accuracy-external-exact-high-orders'
P=Path(sys.argv[2]) if len(sys.argv)>2 else B.parent/'erk-accuracy-geometric-continuum-holdout'
def read(p):return json.load(gzip.open(p,'rt') if p.suffix=='.gz' else open(p))
new=read(B/'external-tables.json'); prior=read(P/'tableaux.json.gz')
S=read(B/'scores.json.gz'); old=read(P/'scores.json.gz')
for k in read(B/'design.json')['priorComparatorOutputs']:S[k]=old[k]
scores={}
with localcontext() as ctx:
    ctx.prec=90
    for k,s in S.items():
        p=s['order']
        if p not in range(6,10):continue
        t=new.get(k,prior.get(k));Q=F
        if k in new and t['names']:
            Q=D; roots=[D(t['squares'][0][0]).sqrt()]
            assert len(t['names'])==1
            def cv(a):return sum(D(F(v).numerator)/D(F(v).denominator)*(roots[0] if i else 1) for i,v in enumerate(a))
        elif k in new:
            def cv(a):assert len(a)==1;return F(a[0])
        else:cv=F
        A=[[cv(v) for v in row] for row in t['A']];b=[cv(v) for v in t['b']]
        T,fac,sym,arity=tree_data(p+1)
        d=defects(A,b,T,fac,Q);e={t:v/sym[t] for t,v in d.items()}
        r={t:v*fac[t] for t,v in d.items()}
        H=sum(math.sqrt(v) for v in hilbert_groups(e,sym,arity,Q).values())
        scores[k]={'hilbert':H}
        for label,v in [('conventionalNorms',e),('relativeNorms',r)]:
            norms={'L1':float(sum(map(abs,v.values()))),'L2':math.sqrt(sum(x*x for x in v.values())),'Linf':float(max(map(abs,v.values())))}
            for n,x in norms.items():
                assert abs(x/s[label][n]-1)<1e-10,(k,label,n,x,s[label][n])
                scores[k][label+'/'+n]=s[label][n]
O={}
for source in (B,P):
    for z in read(source/'observations.json.gz'):
        for v in z['observations']:
            k=v['method']
            if k not in scores or (source==P and k in new):continue
            ix=(z['id'],v['state'],v['step'],k)
            assert ix not in O; O[ix]=v
M=sorted({k[0] for k in O})
assert len(M)==5
arch=read(B/'summary.json.gz')['comparison']
def calc(p,mode):
    G=defaultdict(list)
    for a,b in itertools.combinations(sorted(k for k in scores if S[k]['order']==p),2):
        f,g=sorted((S[a]['family'],S[b]['family']))
        if f==g:continue
        n=int(a in new)+int(b in new)
        if mode=='containsNew' and n==0 or mode=='newOnly' and n!=2:continue
        G[f,g].append((a,b))
    def stat(label,models=M,groups=G):
        den=err=hit=tot=0.;count=0
        for m in models:
            for pairs in groups.values():
                w=1/(len(models)*len(groups)*len(pairs)*18)
                for a,b in pairs:
                    u=math.log2(scores[a][label])-math.log2(scores[b][label])
                    for i in range(6):
                        for j in range(3):
                            x,y=O[m,i,j,a],O[m,i,j,b]
                            assert not x['intendedInvalidStages'] and not y['intendedInvalidStages']
                            x,y=x['truncation'],y['truncation']
                            assert min(x,y)>0
                            z=math.log2(x)-math.log2(y)
                            den+=w*z*z;err+=w*(z-u)**2
                            if abs(z)>1e-12:
                                pd=(scores[a][label]>scores[b][label])-(scores[a][label]<scores[b][label])
                                hit+=w*(float(pd==(1 if z>0 else -1)) if pd else .5);tot+=w
                            count+=1
        return {'skill':1-err/den,'rank':hit/tot,'pairs':count}
    out={}
    for l in next(iter(scores.values())):
        r=stat(l)
        if l!='hilbert':
            ref=arch[mode][str(p)]['scores']['truncation'][l]
            assert abs(r['skill']-ref['skill'])<1e-10,(p,mode,l,r,ref['skill'])
            assert abs(r['rank']-ref['rank'])<1e-10,(p,mode,l,r,ref['rank'])
        r['byModel']={m:stat(l,[m]) for m in M}
        folds=[stat(l,groups={g:ps for g,ps in G.items() if f not in g})['skill'] for f in set(itertools.chain.from_iterable(G)) if any(f not in g for g in G)]
        r['leaveFamilyRange']=[min(folds),max(folds)] if folds else None
        out[l]=r
    return out
print(json.dumps({'scores':scores,'panels':{mode:{p:calc(p,mode) for p in range(6,10)} for mode in ('containsNew','newOnly')}},indent=2,sort_keys=True))
