"""No-fit comparison to existing exact-arithmetic local truncation observations.

Do not count a trajectory, step, format, or repeated method as an independent
source. Only same-order distinct-family pairs are scored; no new ODE solves.
"""
import json,gzip,argparse,sys,math,itertools,hashlib
from pathlib import Path
from collections import defaultdict,Counter
from statistics import mean,median
from scalar_profile import Q,full_jet_eval
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--lane',type=Path)
args=P.parse_args();R=args.repo;LANE=args.lane
IN={}
def source(d,n,local=None):
    p=R/d/n
    if not p.exists()and local and LANE:p=LANE/local/'deliverable'/n
    assert p.exists(),p
    IN[d+'/'+n]=hashlib.sha256(p.read_bytes()).hexdigest();return p
def read(p):return json.load(gzip.open(p,'rt'))if str(p).endswith('.gz')else json.loads(Path(p).read_text())
G=read('scalar-groups.json.gz');S=read('scalar-scores.json.gz')
def pair(x):return tuple(Q(a)for a in x)
MEAS={}
for k,z in G.items():
    s=S[k]
    MEAS[k]={'conventionalL1':pair(z['conventionalL1']),'conventionalL2':pair(z['conventionalL2Squared']),
             'relativeLinf':pair(z['relativeLinf']),'groupedL1':pair(s['groupedL1']),
             'vertex':pair(s['vertexValue']),'scalarMinimax':(Q(s['lower']),Q(s['upper']))}
def mid(v):return sum(v)/2
def sign(a,b):return 1 if a[0]>b[1]else -1 if b[0]>a[1]else 0
def family(k):
    # Retain frozen construction tags, conservatively group the explicit
    # shared Verner author family label for classical independent sources.
    f=G[k]['family']
    return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def observations_atlas():
    D='erk-accuracy-measures-application-atlas'
    catalog=read(source(D,'catalog.json'));data=read(source(D,'aggregates.json.gz'))
    # Benign scientific numerical math/physics/engineering models only.
    # Existing aliases do not increment the independent model count.
    excluded={'biology and physiology','ecology and compartment mathematics'}
    C={z['id']:z['broad_domain']for z in catalog if z['broad_domain']not in excluded and z['id']==z['duplicate_group']}
    a={}
    for v in data['data']:
        z=dict(zip(data['columns'],v))
        if z['id'] not in C or z['bits']!=53 or z['method']not in G:continue
        assert z['n_successful_local']==4
        a[z['id'],z['method'],0]=z['median_trunc']
    return a,C
def observations_geo():
    files=[('erk-accuracy-geometric-continuum-holdout','observations.json.gz',None),
           ('erk-accuracy-external-exact-high-orders','observations.json.gz',None),
           ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-observations.json.gz','qd-exact-reconstruction'),
           ('erk-accuracy-feagin-exact-reconstruction','observations.json.gz','feagin-exact-reconstruction'),
           ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','observations.json.gz','hairer-ono-exact-reconstruction'),
           ('erk-accuracy-baker-exact-reconstruction','observations.json.gz','baker-exact-reconstruction'),
           ('erk11-min17-accuracy-stability','observations.json.gz','erk11-min17-accuracy'),
           ('erk12-current-upper20-accuracy-stability','observations.json.gz','erk12-upper20-accuracy')]
    a={};C={};duplicates=0
    for d,n,l in files:
        for z in read(source(d,n,l)):
            C[z['id']]=z['id']
            for v in z['observations']:
                k=v['method']
                if k not in G or v['intendedInvalidStages']:continue
                t=(z['id'],k,(v['state'],v['step']));u=v['truncation']
                if t in a:
                    assert math.isclose(u,a[t],rel_tol=1e-9,abs_tol=1e-300),(t,u,a[t]);duplicates+=1
                a[t]=u
    return a,C,duplicates

def compute(a,C,p,drop=None):
    methods=sorted({k for m,k,cell in a if G[k]['p']==p and family(k)!=drop})
    pairs=defaultdict(list)
    for x,y in itertools.combinations(methods,2):
        f=tuple(sorted((family(x),family(y))))
        if f[0]!=f[1]:pairs[f].append((x,y))
    if not pairs:return None
    domains=defaultdict(list)
    for m in C:domains[C[m]].append(m)
    cells=defaultdict(set)
    for m,k,s in a:
        if k in methods:cells[m,k].add(s)
    accum={f:defaultdict(list)for f in next(iter(MEAS.values()))}
    pred={}
    for ps in pairs.values():
        for x,y in ps:
            for q,X in MEAS[x].items():
                Y=MEAS[y][q];a0,b0=mid(X),mid(Y)
                lg=(math.log2(float(a0))-math.log2(float(b0))) if min(a0,b0)>0 else None
                if lg is not None and q=='conventionalL2':lg*=.5
                pred[x,y,q]=lg,sign(X,Y)
    for m in sorted(C):
        for f,allpairs in pairs.items():
            for x,y in allpairs:
                valid=sorted(cells[m,x]&cells[m,y])
                if not valid:continue
                for s in valid:
                    u,v=a[m,x,s],a[m,y,s]
                    if u<=0 or v<=0:continue
                    yy=math.log2(u)-math.log2(v)
                    if abs(yy)<1e-12:continue
                    for q,X in MEAS[x].items():
                        xx,sgn=pred[x,y,q]
                        row=(yy*yy,(yy-xx)**2 if xx is not None else None,(1+(1 if yy>0 else -1)*sgn)/2)
                        accum[q][C[m],m,f,(x,y)].append(row)
    out={}
    for q,V in accum.items():
        # Average repeated cells, then formula pairs, pedigree pairs, model,
        # then domain; do not allow aliases or formats to inflate sample size.
        rows=[(d,m,f,k,*[mean(z[i]for z in a if z[i]is not None)if any(z[i]is not None for z in a)else None for i in range(3)])for(d,m,f,k),a in V.items()]
        def collapse(L,level):
            H=defaultdict(list)
            for z in L:H[z[:level]].append(z[-3:])
            return [(*k,*[mean(z[i]for z in v if z[i]is not None)if any(z[i]is not None for z in v)else None for i in range(3)])for k,v in H.items()]
        v=rows
        for level in (3,2,1,0):
            if v:v=collapse(v,level)
        if not v:continue
        base,err,rank=v[0]
        out[q]={'skill':1-err/base if err is not None and base else None,'rank':rank,
                'finiteFormulaGroups':sum(r[-2]is not None for r in rows),'formulaGroups':len(rows),'cellComparisons':sum(map(len,V.values()))}
    return {'methods':len(methods),'pedigrees':len(set(map(family,methods))),'formulaPairs':sum(map(len,pairs.values())),
            'pedigreePairs':len(pairs),'models':len(C),'domains':len(set(C.values())),'scores':out}

def all_results(a,C):
    ans={}
    for p in sorted({G[k]['p']for m,k,j in a}):
        z=compute(a,C,p)
        if z is None:continue
        if z['pedigrees']>=3:
            L=[]
            for f in sorted({family(k)for m,k,j in a if G[k]['p']==p}):
                t=compute(a,C,p,f)
                if t:L.append(t['scores'])
            for k,w in z['scores'].items():
                w['dropPedigreeSkill']=[min(v[k]['skill']for v in L if k in v and v[k]['skill']is not None),max(v[k]['skill']for v in L if k in v and v[k]['skill']is not None)]
                w['dropPedigreeRank']=[min(v[k]['rank']for v in L if k in v),max(v[k]['rank']for v in L if k in v)]
        ans[str(p)]=z
    return ans

def detest_scalar():
    # Independent exact scalar-series replay of the three autonomous A-block
    # tests. No new application count, no floating or full reference solves.
    D='erk-accuracy-measures-structural-validation';f=source(D,'detest_local.py')
    t=R/'erk-accuracy-measures-high-order-trajectory'
    import importlib.util
    save=sys.argv;sys.argv=[str(f),'--tables-dir',str(t)]
    spec=importlib.util.spec_from_file_location('detest_check',f);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);sys.argv=save
    O={};C={q:q for q in ('A1','A2','A4')};checked=0
    for q in C:
        for k,z in m.M.items():
            p=z['p'];R0={tuple(v['profile']):Q(v['bounds'][0])for v in G[k]['coefficients']}
            a={'A1':[Q(-1),Q(-1)]+[Q(0)]*(p-1),'A2':[Q(-1,2),Q(-3,2),Q(-3),Q(-3)]+[Q(0)]*(p-3),
               'A4':[Q(19,80),Q(9,40),Q(-1,40)]+[Q(0)]*(p-2)}[q]
            y,ref=m.rkj(q,z['tab'],p+1),m.exactjet(q,p+1)
            assert len(y)==len(ref)==1 and y[0][:p+1]==ref[0][:p+1]
            e=y[0][p+1]-ref[0][p+1];v=full_jet_eval(R0,p,a)
            assert e==v,(q,k,e,v)
            O[q,k,0]=float(abs(e));checked+=1
    return all_results(O,C),checked

if __name__=='__main__':
    a,C=observations_atlas();A=all_results(a,C)
    b,D,duplicates=observations_geo();B=all_results(b,D)
    E,checked=detest_scalar()
    result={'atlas':A,'geometricPanel':B,'detestAutonomous':E,
            'atlasCaseIDs':sorted(C),'geoCaseIDs':sorted(D),'geoDuplicateRowsCollapsed':duplicates,
            'scalarExactDirectChecks':checked,'inputHashes':IN,
            'scope':'No fit. Skill 1 minus weighted log2 pair-ratio squared error over squared truth ratio (equal-method baseline); rank omits exact/near ties, half-credit predictor overlap. Separate panels not pooled.'}
    Path('score-comparison.json').write_text(json.dumps(result,sort_keys=True,indent=1,allow_nan=False)+'\n')
    for k,X in result.items():
      if k not in ('atlas','geometricPanel','detestAutonomous'):continue
      for p,z in X.items():
        print(k,p,z['methods'],z['pedigrees'],z['models'],{k:[round(v['skill'],4),round(v['rank'],4)]for k,v in z['scores'].items()})
