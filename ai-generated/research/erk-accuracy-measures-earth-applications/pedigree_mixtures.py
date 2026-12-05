"""Non-extreme, matched-stability control: convex mixtures of published RK outputs at fixed z^6 coefficient.
Each mixture is an actual explicit RK tableau. Derived methods are NOT independent published families.
"""
import json,sys,argparse,statistics as st,itertools,gzip,math,multiprocessing,collections
from functools import cache
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.stats import spearmanr
import gmpy2 as G
from earth_atlas import S as EARTH
pp=argparse.ArgumentParser();pp.add_argument('--tables-dir',type=Path,required=True);pp.add_argument('--atlas-dir',type=Path,required=True);pp.add_argument('--workers',type=int,default=3);pp.add_argument('--output',type=Path);pp.add_argument('--write-observations',type=Path);args=pp.parse_args()
sys.path[:0]=[str(args.tables_dir.resolve()),str(args.atlas_dir.resolve())];import tables as T;import local
Q=G.mpq
cases=[('earth',x) for x in EARTH]+[('other',x) for x in json.loads((args.atlas_dir/'catalog.json').read_text()) if x['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer')]
def lin(tab):
    A,b=tab;s=len(b);u=[Q(1)]*s;pol=[Q(1)]
    for i in range(s):
        pol.append(sum(x*y for x,y in zip(b,u)));u=[sum(a*u[j] for j,a in enumerate(r)) for r in A]
    while pol[-1]==0:pol.pop()
    return pol
def defect(tab):
    A,b=tab
    @cache
    def u(t):
        if not t:return [Q(1)]*len(A)
        v=[]
        for ch in t:
            zz=u(ch);v.append([sum(a*zz[j] for j,a in enumerate(row)) for row in A])
        return [math.prod(aa) for aa in zip(*v)]
    return [T.fac(t)*sum(x*y for x,y in zip(b,u(t)))-1 for t in T.trees(6)]
BASE={m:z for m,z in T.load().items() if z['group']=='published' and z['p']==5 and len(lin(z['tab']))<=7}
methods={};ranks={};witness={};parents={};baseR={m:defect(z['tab']) for m,z in BASE.items()}
for s0 in ('1/720','1/800'):
 a=Q(s0);p6={m:(lin(z['tab'])+[Q(0)]*7)[6] for m,z in BASE.items()};rows=[]
 for m,u in p6.items():
    if u==a:rows.append((m,{m:Q(1)}))
    for n,v in p6.items():
        if not u<a<v:continue
        th=(v-a)/(v-u);rows.append((m+' + '+n,{m:th,n:1-th}))
 for key,ws in rows:
    tab=T.assemble([(BASE[m]['tab'],w) for m,w in ws.items()]);z={'family':key,'group':'bounded convex mixture','p':5,'tab':tab};s=T.analyze(z)
    assert all(w>0 for w in ws.values()) and sum(ws.values())==1
    assert lin(tab)==[Q(1,math.factorial(k)) for k in range(6)]+[a]
    d=defect(tab);assert d==[sum(w*baseR[m][i] for m,w in ws.items()) for i in range(len(d))]
    ps={BASE[m]['family'] for m in ws}
    methods[(s0,key)]=(ws,tab,s,d);parents[s0,key]=ps
 X=[methods[(s0,key)][3] for key,ws in rows];M=sp.Matrix([[sp.Rational(str(x-z)) for x,z in zip(y,X[0])] for y in X]);ranks[s0]=M.rank()
 rr=M.T.rref()[1][:5];cc=M[list(rr),:].rref()[1][:5];minor=M[list(rr),list(cc)].det()
 assert len(rr)==len(cc)==5 and minor
 primes=[p for p in (101,103,107,109,113,127) if int(minor.q)%p and int(minor.p)%p];p0=primes[0]
 witness[s0]={'commonBlockStages':sum(len(v['tab'][1]) for v in BASE.values()),'base':rows[0][0],'differences':[rows[i][0] for i in rr],'treeIndex0':list(cc),'trees':[repr(T.trees(6)[k]) for k in cc],'determinant':str(minor),'prime':p0,'detModulo':int(minor.p)*pow(int(minor.q),-1,p0)%p0}
with G.context(precision=216):
    mtabs={m:local.qt(z['tab'],208) for m,z in BASE.items()};mix={k:local.qt(z[1],208) for k,z in methods.items()}
def run(i):
    source,s=cases[i];f=local.compile_model(s);vals={};eq={}
    with G.context(precision=212):
        H=local.num(s['h']);yy=tuple(map(local.num,s['x0']));zz=G.mpfr(0);y1,_,_=local.ref(f,zz,yy,2*H)
        for reg,t,y in [(0,zz,yy),(1,2*H,y1)]:
            for div in (1,2):
                h=H/div;truth,rf,sub=local.ref(f,t,y,h);delta=tuple(v-u for v,u in zip(truth,y));d={m:local.fieldstep(f,t,y,h,tab,208) for m,tab in mtabs.items()}
                one={}
                for k,(w,tab,sc,bres) in methods.items():
                    inc=[sum(G.mpfr(v)*d[m][j] for m,v in w.items()) for j in range(len(y))]
                    if i in (0,len(EARTH),len(cases)-1):
                        direct=local.fieldstep(f,t,y,h,mix[k],208);assert local.dif(direct,inc)<G.mpfr(2)**-198*(1+local.norm(inc)),k
                    one[k]=inc
                for target in ranks:
                    group={k:inc for k,inc in one.items() if k[0]==target};v=list(group.values());spread=max(local.dif(a,v[0]) for a in v);same=spread<=64*G.mpfr(2)**-195*(1+local.norm(delta))
                    re={k[1]:float(local.dif(a,delta)) for k,a in group.items()};assert max(re.values())>64*rf
                    vals[str((reg,div,target))]=dict(errors=re,spread_ratio=max(re.values())/min(re.values()),identical=bool(same),target=target,reg=reg,div=div)
    return s['id'],vals
def avg(obs):
    def rec(D,j):
        if not D:return None
        if j==len(D[0][0]):return st.mean(z for k,z in D)
        gr=collections.defaultdict(list)
        for k,v in D:gr[k[j]].append((k,v))
        return st.mean(rec(l,j+1) for l in gr.values())
    return rec(obs,0)
def value(target,obs,k,mechanisms,disjoint=True,exclude=None):
    result=[];npair=set();byModel={};actual=[]
    ms=[n for a,n in methods if a==target and (not exclude or exclude not in parents[(a,n)])]
    for src,s in cases:
        if mechanisms not in ('both',src):continue
        uv=[]
        for r in obs[s['id']].values():
            if r['target']!=target or r['identical']:continue
            uv.append((r['reg'],r['div'],r['errors']))
        if not uv:continue
        per=[]
        for i,j in itertools.combinations(ms,2):
            if disjoint and parents[(target,i)]&parents[(target,j)]:continue
            x,y=methods[(target,i)][2][k],methods[(target,j)][2][k]
            out=[]
            for reg,div,v in uv:
                a,b=map(lambda m:float(f'{v[m]:.9g}'),(i,j))
                if a==b:continue
                sign=lambda x:(x>0)-(x<0)
                out.append((1+sign(x-y)*sign(a-b))/2)
            if out:
                # Different method pairs with same two pedigree sets receive equal aggregate
                # weight; siblings Higham-Hall vs Higham-Hall S are not separate families.
                pp=tuple(sorted((tuple(sorted(parents[target,i])),tuple(sorted(parents[target,j])))))
                npair.add(pp);per.append(((pp,),st.mean(out)))
        if per:
            z=avg(per);byModel[s['id']]=z;group=(src,s.get('broad_domain',s['domain']),s['subtype'],s['duplicate_group']);result.append((group,z))
    if not result:return None
    dg=set(k[1] for k,a in result)
    return dict(score=avg(result),nModels=len(result),nParentPairComparisons=len(npair),leaveDomain=[min(avg([(k,v) for k,v in result if k[1]!=d]) for d in dg),max(avg([(k,v) for k,v in result if k[1]!=d]) for d in dg)],modelQuantiles=np.quantile(list(byModel.values()),[0,.1,.5,.9,1]).tolist())
if __name__=='__main__':
    with multiprocessing.get_context('fork').Pool(args.workers) as po:obs=dict(po.imap_unordered(run,range(len(cases))))
    if args.write_observations:
        with gzip.GzipFile(args.write_observations,'wb',mtime=0) as f:f.write(json.dumps(obs,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
    out={'basis':[m for m in BASE],'mixtures':{},'empirical':{},'affineResidualRanks':ranks,'exactMinorWitness':witness}
    for (a,m),(w,_,sc,d) in methods.items():out['mixtures'][a+'@'+m]={'fractions':{k:str(v) for k,v in w.items()},'score':sc}
    for a in ranks:
        out['empirical'][a]={};print('target',a,'n',sum(k[0]==a for k in methods),'r',ranks[a])
        IDs=[];spreads=[]
        for k,v in obs.items():
            rr=[r for r in v.values() if r['target']==a]
            if all(r['identical'] for r in rr):IDs.append(k)
            else:spreads.append(st.median(r['spread_ratio'] for r in rr if not r['identical']))
        out['empirical'][a].update(allSame=sorted(IDs),modelMaxMinRatioQuantiles=np.quantile(spreads,[0,.1,.5,.9,1]).tolist())
        print('same',sorted(IDs),'spread',np.quantile(spreads,[.1,.5,.9]))
        for src in ('earth','other','both'):
          for md in ('relativeTreeLinf','treeL2','treeL1','treeLinf','chainError','branchedL2'):
            q=value(a,obs,md,src);out['empirical'][a][src+'/'+md]=q
            if q and src=='both':print(md,'disjoint',q['score'],'pairs',q['nParentPairComparisons'],'lodo',q['leaveDomain'])
        out['empirical'][a]['relativeMaxDeletedParents']={f:value(a,obs,'relativeTreeLinf','both',True,f) for f in set.union(*(v for (t,k),v in parents.items() if t==a))}
    if args.output:args.output.write_text(json.dumps(out,sort_keys=True,allow_nan=False,indent=1)+'\n')
