"""Read the pinned exact tableau panel already used for scalar minimax."""
import json,gzip,hashlib,sys,importlib.util
from pathlib import Path
from scalar_profile import Q
from flint import ctx
def load_file(p):
    return json.load(gzip.open(p,'rt')) if str(p).endswith('.gz') else json.loads(Path(p).read_text())
def catalog(repo):
    repo=Path(repo);S=repo/'erk-accuracy-scalar-minimax-profile'
    pinned=json.loads((S/'scalar-input-hashes.json').read_text())
    for f,h in pinned.items():
        assert hashlib.sha256((repo/f).read_bytes()).hexdigest()==h,('different input',f)
    sys.path.insert(0,str(repo/'erk-accuracy-external-exact-high-orders'))
    import core,algebra
    sys.path.insert(0,str(repo/'erk-accuracy-he-huang-qd-exact-reconstruction'))
    sys.path.insert(0,str(repo/'erk-accuracy-feagin-exact-reconstruction'))
    from mixed import mixed_load
    D={}
    def add(k,p,f,group,A,b,kind='rational',ring=None):
        D[k]={'order':p,'family':f,'group':group,'table':(A,b),'kind':kind,'ring':ring}
    for key,p,A,b in [
      ('Heun2',2,[[],[1]],['1/2','1/2']),
      ('Midpoint2',2,[[],['1/2']],[0,1]),
      ('Kutta3',3,[[],['1/2'],[-1,2]],['1/6','2/3','1/6']),
      ('RK4',4,[[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6']),
      ('3/8',4,[[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8'])]:
        add(key,p,key,'standard-reference',tuple(tuple(Q(x)for x in row)for row in A),tuple(map(Q,b)))
    M=repo/'erk-accuracy-measures-high-order-trajectory'/'tables.py'
    spec=importlib.util.spec_from_file_location('canonical_midorder',M);t=importlib.util.module_from_spec(spec);spec.loader.exec_module(t)
    for k,z in t.load().items():add(k,z['p'],z['family'],z['group'],*z['tab'])
    for d,files,group in [
      ('erk-accuracy-external-exact-high-orders',['external-tables.json'],'published-radical'),
      ('erk-accuracy-he-huang-qd-exact-reconstruction',['qd-exact-tables.json'],'published-radical'),
      ('erk-accuracy-feagin-exact-reconstruction',['feagin-exact-tables.json','feagin12-exact-tables.json'],'published-radical'),
      ('erk-accuracy-hairer-ono-curtis-exact-reconstruction',['exact-tables.json','exact-tables-curtis.json','exact-tables12.json'],'published-radical'),
      ('erk-accuracy-baker-exact-reconstruction',['exact-tables.json.gz'],'exact-nearby')]:
        for f in files:
            for k,z in load_file(repo/d/f).items():
                r,T=mixed_load(z)if z.get('kind')=='quadratic-cubic'else algebra.load(z)
                A,b=T;tag='exact-nearby'if 'nearby'in k else group
                if all(not any(a[1:])for row in A+(b,)for a in row):
                    add(k,z['order'],z['family'],tag,tuple(tuple(a[0]for a in row)for row in A),tuple(a[0]for a in b))
                else:add(k,z['order'],z['family'],tag,A,b,'algebra',r)
    for k,d,fam in [('RKResearchERK11-min17','erk11-min17-accuracy-stability','repeated-terminal-real17'),
                    ('RKResearchERK12-upper20','erk12-current-upper20-accuracy-stability','offmesh-interleaved-repeat')]:
        z=load_file(repo/d/'tableau-enclosures.json')
        add(k,z['order'],fam,'internal-exact',tuple(tuple(tuple(map(Q,a))for a in row)for row in z['A']),tuple(tuple(map(Q,a))for a in z['b']),'enclosure')
    d='erk-accuracy-equal-stability-polynomial-high-orders'
    for k,z in load_file(repo/d/'tableaux.json.gz').items():
        if k in ('ERK11-offmesh20','ERK11-signed25','ERK11-weighted23') and z.get('kind')=='uncorrected':
            add(k,11,z['pedigree'],'internal-exact',tuple(tuple(map(Q,row[:i]))for i,row in enumerate(z['A'])),tuple(map(Q,z['b'])))
    G=load_file(S/'scalar-groups.json.gz')
    assert set(D)==set(G)
    for k,z in D.items():
        assert z['order']==G[k]['p'] and z['family']==G[k]['family'] and len(z['table'][1])==G[k]['stages']
        z['literalTableauHash']=G[k]['literalTableauHash']
    return D,pinned
