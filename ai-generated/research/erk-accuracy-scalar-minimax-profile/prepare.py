"""Rebuild the compact scalar profile inputs directly from existing tableaux.

All allowed inputs are prior exact mathematical research packets; no new ODE
simulation or application umbrella is added here.  External certificates
are not re-proved, but the signed scalar coefficients are newly computed.
"""
import json,gzip,argparse,math,sys,hashlib,time,importlib.util
from pathlib import Path
from collections import defaultdict
from functools import cache
from scalar_profile import *

P=argparse.ArgumentParser()
P.add_argument('--repo',type=Path,required=True,help='Repository research directory')
P.add_argument('--lane',type=Path,help='Optional isolated staging-lane fallback for unpublished peer packets')
P.add_argument('--only',nargs='*',help='Restrict to the displayed aliases for development')
P.add_argument('--skip-mixed',action='store_true')
args=P.parse_args()
REPO=args.repo;LANE=args.lane
sys.set_int_max_str_digits(0)
IN={}
def source(dir,name,local=None):
    p=REPO/dir/name
    if not p.exists()and local and LANE:p=LANE/local/'deliverable'/name
    assert p.is_file(),p
    IN[str(Path(dir)/name)]=hashlib.sha256(p.read_bytes()).hexdigest()
    return p
def read(p):
    return json.load(gzip.open(p,'rt'))if p.suffix=='.gz'else json.loads(p.read_text())
def imported(file,name):
    spec=importlib.util.spec_from_file_location(name,file);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m);return m
EXT='erk-accuracy-external-exact-high-orders'
for f in ('core.py','algebra.py'):source(EXT,f)
sys.path.insert(0,str(REPO/EXT))
import core,algebra
ctx.prec=448
def ringballs(r,T):
    B=r.arb_basis()
    return tuple(tuple(r.evaluate(a,B)for a in row)for row in T[0]),tuple(r.evaluate(x,B)for x in T[1])

def normballs(A,b,p):
    """Independent all-tree interval grouping, with full conventional norms."""
    s=len(b);one=(arb(1),)*s;zero=arb(0)
    Ar=[[(j,x)for j,x in enumerate(row)if not x.is_zero()]for row in A]
    Br=[(j,x)for j,x in enumerate(b)if not x.is_zero()]
    @cache
    def av(t):
        v=phi(t);return tuple(sum((a*v[j]for j,a in row),zero)for row in Ar)
    def phi(t):return one if not t else tuple(math.prod(v,start=arb(1))for v in zip(*(av(u)for u in t)))
    R={};L1=arb(0);L2=arb(0);rmaxL=arb(0);rmaxU=arb(0)
    for t in core.trees(p+1):
        v=phi(t);w=sum((a*v[j]for j,a in Br),zero)
        z=w*core.fac(t)-1;c=z/(core.fac(t)*core.sym(t));m=profile(t)
        R[m]=R.get(m,zero)+c
        L1+=abs(c);L2+=c*c
        rmaxL=max(rmaxL,abs(z).lower());rmaxU=max(rmaxU,abs(z).upper())
    av.cache_clear()
    return R,L1,L2,rmaxL.union(rmaxU)

def get_rational(z):
    A,b=z['A'],z['b'];return tuple(tuple(Q(x)for x in row[:i])for i,row in enumerate(A)),tuple(map(Q,b))
def base(A,b):
    return tuple(tuple(Q(x)for x in row)for row in A),tuple(map(Q,b))
D=[]
def add(key,p,f,group,kind,T,prov):
    if args.only and key not in args.only:return
    D.append(dict(key=key,p=p,family=f,group=group,kind=kind,T=T,source=prov))
for key,p,A,b in [
 ('Heun2',2,[[],[1]],['1/2','1/2']),
 ('Midpoint2',2,[[],['1/2']],[0,1]),
 ('Kutta3',3,[[],['1/2'],[-1,2]],['1/6','2/3','1/6']),
 ('RK4',4,[[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6']),
 ('3/8',4,[[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8'])]:
    add(key,p,key,'standard-reference','rational',base(A,b),'standard tableau, literal rational coefficients in prepare.py')
MID='erk-accuracy-measures-high-order-trajectory'
source(MID,'published-tableaux.json');T=imported(source(MID,'tables.py'),'midorder_tables')
for k,z in T.load().items():
    add(k,z['p'],z['family'],z['group'],'rational',z['tab'],MID)
for k,z in read(source(EXT,'external-tables.json')).items():
    add(k,z['order'],z['family'],'published-radical','algebra',z,EXT)
QD='erk-accuracy-he-huang-qd-exact-reconstruction'
for k,z in read(source(QD,'qd-exact-tables.json','qd-exact-reconstruction')).items():
    add(k,z['order'],z['family'],'published-radical','algebra',z,QD)
FE='erk-accuracy-feagin-exact-reconstruction'
for k,z in read(source(FE,'feagin-exact-tables.json','feagin-exact-reconstruction')).items():
    add(k,z['order'],z['family'],'published-radical','algebra',z,FE)
if not args.skip_mixed:
    for k,z in read(source(FE,'feagin12-exact-tables.json','feagin-exact-reconstruction')).items():
        add(k,z['order'],z['family'],'exact-nearby','mixed',z,FE)
HC='erk-accuracy-hairer-ono-curtis-exact-reconstruction'
for f in ('exact-tables.json','exact-tables-curtis.json','exact-tables12.json'):
    for k,z in read(source(HC,f,'hairer-ono-exact-reconstruction')).items():
        add(k,z['order'],z['family'],'exact-nearby'if 'nearby'in k else'published-radical','algebra',z,HC)
BK='erk-accuracy-baker-exact-reconstruction'
for k,z in read(source(BK,'exact-tables.json.gz','baker-exact-reconstruction')).items():
    add(k,z['order'],z['family'],'exact-nearby','algebra',z,BK)
# Compare the project's actual minimum/upper attaining tableaux, not only
# external formulas.  The previously isolated-root enclosures are kept intact.
for k,d,l,fam in [('RKResearchERK11-min17','erk11-min17-accuracy-stability','erk11-min17-accuracy','repeated-terminal-real17'),
                  ('RKResearchERK12-upper20','erk12-current-upper20-accuracy-stability','erk12-upper20-accuracy','offmesh-interleaved-repeat')]:
    z=read(source(d,'tableau-enclosures.json',l));add(k,z['order'],fam,'internal-exact','enclosure',z,d)
EQ='erk-accuracy-equal-stability-polynomial-high-orders'
for k,z in read(source(EQ,'tableaux.json.gz','equal-polynomial-high')).items():
    if z.get('p')==11 and z.get('kind')=='uncorrected' and k in ('ERK11-offmesh20','ERK11-signed25','ERK11-weighted23'):
        add(k,z['p'],z['pedigree'],'internal-exact','rational',get_rational(z),EQ)

def load_mixed(z):
    # Use the already-audited mixed integer arithmetic; its source is pinned.
    for d,f,l in ((QD,'qd.py','qd-exact-reconstruction'),(FE,'feagin.py','feagin-exact-reconstruction'),(FE,'mixed.py','feagin-exact-reconstruction')):
        q=source(d,f,l);sys.path.insert(0,str(q.parent))
    from mixed import mixed_load
    return mixed_load(z)

def fingerprint(kind,T):
    # Literal equality of rational coefficients is recognized across source
    # representations. Different algebraic bases are not assumed equivalent.
    if kind=='rational':
        A,b=T;Z={'A':[list(map(str,r))for r in A],'b':list(map(str,b))}
    elif kind in ('algebra','mixed') and all(not any(Q(x)for x in a[1:])for row in T['A']+[T['b']]for a in row):
        Z={'A':[[str(Q(a[0]))for a in row]for row in T['A']],'b':[str(Q(a[0]))for a in T['b']]}
    else:
        Z={k:T[k]for k in ('A','b','names','squares','baseNames','cubicPolynomial','cubicRootIsolation')if k in T}
    return hashlib.sha256(json.dumps(Z,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def compute(z):
    key,p,kind,T=z['key'],z['p'],z['kind'],z['T'];ctx.prec=448
    sourceGroupCount=None;lowerRadius=0.;representation=fingerprint(kind,T)
    if kind=='rational':
        A,b=T;R,_=defect(A,b,p);U,L1,L2,rel=group_trees((A,b),p,core);assert R==U
        proof='exact independent formal scalar recurrence and rational all-tree grouping'
        sourceGroupCount=len(R)
    elif kind=='enclosure':
        A,b=tuple(tuple(from_endpoints(x)for x in row)for row in T['A']),tuple(from_endpoints(x)for x in T['b'])
        R,lowerRadius=defect(A,b,p,True);U,L1,L2,rel=normballs(A,b,p)
        proof='independent formal scalar and all-tree interval enclosures from certified isolated-root tableau'
        assert all(R.get(m,arb(0)).overlaps(U.get(m,arb(0)))for m in set(R)|set(U))
        R={m:R.get(m,arb(0)).intersection(U.get(m,arb(0)))for m in set(R)|set(U)}
    else:
        ring,T=load_mixed(T)if kind=='mixed'else algebra.load(T)
        A,b=ringballs(ring,T)
        denom=g.lcm(*(Q(x).denominator for row in T[0]+(T[1],)for a in row for x in a))
        # The huge-denominator nearby charts already have separate exact
        # order certificates. Use two independent interval recurrences here
        # rather than redo expensive exact degree-24 integral products.
        if p>=10 and denom.bit_length()>2048:
            R,lowerRadius=defect(A,b,p,True);U,L1,L2,rel=normballs(A,b,p)
            assert all(R.get(m,arb(0)).overlaps(U.get(m,arb(0)))for m in set(R)|set(U))
            R={m:R.get(m,arb(0)).intersection(U.get(m,arb(0)))for m in set(R)|set(U)}
            proof='two independent interval recurrences from the exact algebraic tableau (large denominator)'
        else:
            exact=exact_grouped(ring,T,p);sourceGroupCount=len(exact);basis=ring.arb_basis()
            R={m:ring.evaluate(v,basis)for m,v in exact.items()}
            U,L1,L2,rel=normballs(A,b,p)
            assert all(R.get(m,arb(0)).overlaps(U.get(m,arb(0)))for m in set(R)|set(U))
            R={m:R[m].intersection(U.get(m,arb(0)))for m in R}
            if p<=8:
                V=group_algebra_trees(ring,T,p,core,algebra);assert V==exact
                proof='exact independent integral algebra scalar recurrence and algebraic all-tree grouping'
            else:proof='exact integral algebra scalar recurrence, independent all-tree interval check'
    meta={k:v for k,v in z.items()if k not in ('key','T')}
    meta.update(treeCount=len(core.trees(p+1)),profileCount=len(flow(p,Q(1),Q(0))[-1]),
        stages=len(b),scalarProof=proof,exactNonzeroGroupCount=sourceGroupCount,literalTableauHash=representation,
        lowerScalarResidualRadius=lowerRadius,
        coefficientType='rational'if kind=='rational'else'algebraic-interval',
        coefficients=[dict(profile=list(m),bounds=list(endpoints(a)))for m,a in sorted(R.items())if nonzero(a)],
        conventionalL1=list(endpoints(L1)),conventionalL2Squared=list(endpoints(L2)),relativeLinf=list(endpoints(rel)))
    return meta
out={}
for z in D:
    t=time.monotonic();out[z['key']]=compute(z)
    print(z['key'],z['p'],len(out[z['key']]['coefficients']),out[z['key']]['scalarProof'],round(time.monotonic()-t,2),'s',flush=True)
core.gzwrite('scalar-groups.json.gz',out)
core.dump('scalar-input-hashes.json',IN)
