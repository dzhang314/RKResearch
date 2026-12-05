"""Cross-source conservative structural census of actually exercised RHS forms.

Whitelisted symbolic arithmetic only; never imports or executes catalogue code.
See README.md. Inputs may be supplied individually, including the pinned wheel.
"""
import argparse,ast,gzip,hashlib,itertools,json,math,operator,sys,zipfile
from pathlib import Path
from collections import defaultdict,Counter
import sympy as sp
from sympy.polys.polyerrors import PolynomialError
WHEEL='df162b28132d8147fce0b02bca22303c1080548b28d27486510e0152f446ccf5'
class Unresolved(Exception):pass
def expr(node,env):
    if isinstance(node,str):node=ast.parse(node,mode='eval').body
    if isinstance(node,ast.Name):return env[node.id]
    if isinstance(node,ast.Constant) and type(node.value) in (int,float):return sp.Rational(str(node.value))
    if isinstance(node,ast.BinOp):
        op={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul,ast.Div:operator.truediv,ast.Pow:operator.pow}
        return op[type(node.op)](expr(node.left,env),expr(node.right,env))
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):
        v=expr(node.operand,env);return -v if isinstance(node.op,ast.USub) else v
    if isinstance(node,ast.Attribute) and isinstance(node.value,ast.Name) and node.value.id=='np' and node.attr=='pi':return sp.pi
    if isinstance(node,ast.Call):
        f=node.func
        name=f.id if isinstance(f,ast.Name) else f.attr if isinstance(f,ast.Attribute) and isinstance(f.value,ast.Name) and f.value.id=='np' else ''
        ops={'sin':sp.sin,'cos':sp.cos,'tan':sp.tan,'cosh':sp.cosh,'sqrt':sp.sqrt,'tanh':sp.tanh,'exp':sp.exp,'max':sp.Max,'min':sp.Min,'abs':sp.Abs,'maximum':sp.Max,'sign':sp.sign,'heaviside':sp.Heaviside}
        if name in ops and not node.keywords:return ops[name](*[expr(a,env) for a in node.args])
    raise Unresolved('outside arithmetic grammar')
def variables(d):return (*sp.symbols('x:'+str(d)),sp.Symbol('time'))
def atlas(s):
    x=variables(len(s['variables']));env=dict(zip(s['variables'],x));env['t']=x[-1]
    for k,v in s['aux']:env[k]=expr(v,env)
    return x,[expr(t,env) for t in s['equations']]
def catalogue(cl,md):
    node=next(n for n in cl.body if isinstance(n,ast.FunctionDef) and n.name=='_rhs')
    d=len(md['initial_conditions']);vv=variables(d);pos=[k.arg for k in node.args.args];pars=md['parameters'];env=dict(zip(pos,vv));env.update({k:sp.Rational(str(val)) for k,val in pars.items()})
    for n in node.body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):env[n.targets[0].id]=expr(n.value,env)
        elif isinstance(n,ast.AugAssign) and isinstance(n.target,ast.Name):
            if not isinstance(n.op,(ast.Add,ast.Sub,ast.Mult)):raise Unresolved('unsupported update')
            z=expr(n.value,env);k=n.target.id;env[k]={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul}[type(n.op)](env[k],z)
        elif isinstance(n,ast.Return) and isinstance(n.value,ast.Tuple):
            return vv,[expr(k,env) for k in n.value.elts]
        else:raise Unresolved('branch or unsupported statement')
    raise Unresolved('no return')
def readj(p):
    raw=p.read_bytes();return json.loads(gzip.decompress(raw) if raw[:2]==b'\x1f\x8b' else raw)
def exact(x,f):
    """Reduced rational components and supports. Polynomial when all dens constant."""
    # Skip the transcendental functions of states/clocks before doing polynomial algebra.
    # Constants, including exp(rational), are allowed as coefficients.
    variables=set(x)
    if any(v.free_symbols & variables for p in f for v in p.atoms(sp.Function)):raise Unresolved('function of state/time')
    if any(not v.exp.is_integer and v.base.free_symbols & variables for p in f for v in p.atoms(sp.Pow)):raise Unresolved('variable noninteger power')
    supp=[];kind='polynomial';degree=0
    for v in f:
        # Most components are manifestly polynomial; avoid symbolic cancellation for
        # arbitrary coefficients, but cancel all actual common factors in rationals.
        try:n=sp.Poly(v,*x);d=sp.Poly(1,*x)
        except PolynomialError:
            n,d=sp.cancel(v).as_numer_denom();n,d=sp.Poly(n,*x),sp.Poly(d,*x)
        if d.total_degree():kind='rational'
        mons=lambda p: tuple(m for m,k in p.terms() if k!=0)
        supp.append((mons(n),mons(d)));degree=max(degree,n.total_degree(),d.total_degree())
    return kind,supp,int(degree)
def fp(x,f):
    d=len(x)-1;kind,supp,deg=exact(x,f)
    if d<=6:
        def perm(q):
            return tuple(tuple(tuple(sorted(tuple(m[k] for k in q)+(m[-1],) for m in part)) for part in supp[i]) for i in q)
        # All permutations canonicalize state labels; same map applied to rows and variables.
        code=min(perm(q) for q in itertools.permutations(range(d)));rule='canonical permutation'
    else:
        # A coarser NECESSARY invariant of a state-label permutation. Differences
        # imply different support, but collisions can merge nonisomorphic stencils.
        code=tuple(sorted(tuple(tuple(sorted((m[-1],m[i],tuple(sorted(m[:i]+m[i+1:-1]))) for m in p)) for p in row) for i,row in enumerate(supp)));rule='label-invariant degree multiset'
    return kind,hashlib.sha256(repr((d,kind,code)).encode()).hexdigest()[:24],deg,rule
def det(n,x):
    t=x[-1];a=x[0]
    if n=='A1':return [-a]
    if n=='A2':return [-a**3/2]
    if n=='A3':return [a*sp.cos(t)]
    if n=='A4':return [a*(1-a/20)/4]
    if n=='A5':return [(a-t)/(a+t)]
    b=x[1]
    if n=='B1':return [2*a*(1-b),b*(a-1)]
    c=x[2];r=sp.sqrt(a*a+b*b)
    if n=='B2':return [b-a,a-2*b+c,b-c]
    if n=='B3':return [-a,a-b*b,b*b]
    if n=='B4':return [-b-a*c/r,a-b*c/r,a/r]
    if n=='B5':return [b*c,-a*c,-sp.Rational(51,100)*a*b]
    raise KeyError(n)
def trajectory(s):
    # Equivalent field for poly support, not coefficient replay. For four
    # originally sourced sparse-polynomial forms read their exact generated terms.
    x=variables(s['dim']);y=x[:-1];t=x[-1];m=s['model'];n=len(y);a=y[0]
    if m=='kepler':
        b,u,v=y[1:];rr=(a*a+b*b)**sp.Rational(-3,2);return x,[u,v,-rr*a,-rr*b]
    if m=='top':b,c=y[1:];return x,[b*c,-a*c,-sp.Rational(s['m'])*a*b]
    if m=='kaps':b=y[1];return x,[-2*a-s['rate']*(a-b*b),a-b-b*b]
    if m=='lorenz':b,c=y[1:];return x,[10*(b-a),a*(28-c)-b,a*b-8*c/3]
    if m=='hires':
        a,b,c,d,e,f,g,z=y;return x,[-171*a/100+43*b/100+832*c/100+sp.Rational(7,10000),171*a/100-875*b/100,-1003*c/100+43*d/100+35*e/1000,832*b/100+171*c/100-112*d/100,-1745*e/1000+43*f/100+43*g/100,69*d/100+171*e/100-43*f/100+69*g/100-280*f*z,280*f*z-181*g/100,-280*f*z+181*g/100]
    if m=='burgers':
        return x,[sp.Rational(n*n,512)*(y[i-1]-2*y[i]+y[(i+1)%n])+sp.Rational(n,4)*(y[i-1]**2-y[(i+1)%n]**2) for i in range(n)]
    if m=='cascade':return x,[-2*a]+[2*(p-q) for p,q in zip(y[:-2],y[1:-1])]+[2*y[-2]]
    if m=='a3':return x,[a*sp.cos(t)]
    if m=='riccati':z=1/(1+t);w=z+sp.sin(t);return x,[w*w-a*a-z*z+sp.cos(t)]
    if m=='pr':return x,[-sp.sin(t)-s['rate']*(a-sp.cos(t))]
    if m=='sir':
        # Straight abstract conserved quadratic transfer, in original unscaled units.
        b=y[1];return x,[-4*a*b,4*a*b-b,b]
    raise KeyError(m)
DNAME={'A1':'linear scalar decay','A2':'scalar cubic decay','A3':'a3','A4':'logistic','A5':'homogeneous time-state quotient','B1':'lotka-volterra-predator-prey','B2':'affine-exchanging-reservoirs','B3':'chain plus dimerization','B4':'rotation coupled to radius','B5':'top'}
# Explicit alias/sibling treatment below is deliberately conservative: a periodic
# drive, phase coordinate or different stencil size adds no additional lineage credit.
ALIAS={'Lorenz':'lorenz','HastingsPowell':'hastings-powell','NoseHoover':'thermal-nosé-hoover','SprottA':'thermal-nosé-hoover','ForcedFitzHughNagumo':'fitzhugh-nagumo','InertialFitzHughNagumo':'fitzhugh-nagumo','ForcedMorrisLecar':'morris-lecar','ForcedRosenzweigMacArthur':'rosenzweig-macarthur','ForcedBrusselator':'brusselator','ForcedToda':'toda-open-four','MolecularDynamics':'unassigned','cascade':'linear-triangular-cascade'}
# For counting within each submitted lineage, first select at most ONE
# successfully fingerprinted representative; old numerical param variants never count.
def main(a):
    R=[];excluded=Counter()
    def add(src,key,group,dom,sub,dim,produce,ref):
        z=dict(study=src,id=key,group=group,domain=dom,subtype=sub,dimension=dim,reference=ref)
        try:k,h,d,r=fp(*produce());z.update(kind=k,signature=h,degree=d,rule=r)
        except (Unresolved,TypeError,StopIteration,PolynomialError,ValueError,ZeroDivisionError,KeyError) as ex:z.update(kind='unclassified',why=str(ex))
        R.append(z)
    for s in readj(a.atlas)+readj(a.earth):
        src='atlas' if 'broad_domain' in s else 'Earth';add(src,s['id'],s['duplicate_group'],s.get('broad_domain',s['domain']),s['subtype'],len(s['variables']),lambda:atlas(s),s['source'])
    v={}
    for s in readj(a.trajectory):v.setdefault(s['model'],s)
    for m,s in v.items():add('trajectory',m,ALIAS.get(m,m),s['domain'],s['structure'],s['dim'],lambda:trajectory(s),s['source'])
    dt=readj(a.detest)
    for n,y in dt['cases'].items():
        x=variables(len(y));add('DETEST',n,DNAME[n],'legacy benchmark',DNAME[n],len(y),lambda:(x,det(n,x)),'https://netlib.org/toms/648.gz')
    assert hashlib.sha256(a.wheel.read_bytes()).hexdigest()==WHEEL
    with zipfile.ZipFile(a.wheel) as z:
        md=json.loads(z.read('dysts/data/chaotic_attractors.json'));classes={cl.name:cl for cl in ast.parse(z.read('dysts/flows.py').decode()).body if isinstance(cl,ast.ClassDef)}
    for r in readj(a.dysts)['cases']:
        if r['status']!='run':excluded[r.get('reason',r['status'])]+=1;continue
        n=r['name'];add('dysts',n,ALIAS.get(n,n),r['field'],r['subtype'],r['dimension'],lambda:catalogue(classes[n],md[n]),r.get('doi') or r['citation'])
    by=defaultdict(list)
    for r in R:by[r['group']].append(r)
    # Prefer applied packet, not a catalogue variant, except prefer a classified
    # representative wherever possible. A group with both a smooth and driving
    # formulation still gets only one for aggregate support counts.
    chosen=[min(rs,key=lambda r:(r['kind']=='unclassified',R.index(r))) for rs in by.values()]
    S=defaultdict(list)
    for r in chosen:
        if 'signature' in r:S[(r['kind'],r['signature'])].append(r['id'])
    cross={k:[z['study']+'/'+z['id'] for z in rs] for k,rs in by.items() if len(rs)>1}
    totals={'tested_formulations':len(R),'source_counts':dict(Counter(x['study'] for x in R)),'ignored_catalogue_entries':dict(excluded),'after_declared_aliases':len(by),'unclassified_after_aliases':sum(z['kind']=='unclassified' for z in chosen),'classified_representatives':dict(Counter(z['kind'] for z in chosen)),'distinct_signatures':dict(Counter(k[0] for k in S)),'rows_with_same_signature_after_declared_merges':{k[1]:v for k,v in S.items() if len(v)>1},'source_shapes':{src:dict(Counter(x['kind'] for x in R if x['study']==src)) for src in sorted({x['study'] for x in R})},'manual_crosswalk':cross}
    out=dict(totals=totals,rows=R)
    with gzip.GzipFile(a.out,'wb',mtime=0) as z:z.write(json.dumps(out,separators=(',',':'),ensure_ascii=False).encode())
    print(json.dumps({k:v for k,v in totals.items() if k not in ('manual_crosswalk','rows_with_same_signature_after_declared_merges')},indent=1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('atlas','earth','trajectory','detest','dysts','wheel','out'):p.add_argument('--'+k,required=True,type=Path)
    main(p.parse_args())
