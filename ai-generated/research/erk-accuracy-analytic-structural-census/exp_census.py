"""Exact rational/exponential dependency census of previously unclassified equations only.
See README. No additional ODE trials and no changes in parameters count here."""
import argparse,sys,os,hashlib,json,gzip,math,ast,zipfile,signal,itertools
from pathlib import Path
from functools import reduce
from collections import defaultdict,Counter
from fractions import Fraction as F
import sympy as sp
from sympy.polys.polyerrors import PolynomialError
B=Path(__file__).resolve().parent
P=argparse.ArgumentParser()
for k in ('census','gaps','application','trajectory','wheel'):P.add_argument('--'+k,required=True,type=Path)
P.add_argument('--out',type=Path,default=B/'analytic-census.json.gz')
a=P.parse_args();sys.path.insert(0,str(a.census));import census as C
def declined(why):raise C.Unresolved(why)
def ab(r):
    if bool(r.is_Rational):return F(str(r)),'one'
    if bool((r/sp.pi).is_Rational):return F(str(r/sp.pi)),'pi'
    declined('frequency not rational or rational-pi')
def rgcd(xs):
    d=math.lcm(*(x.denominator for x in xs));n=math.gcd(*(abs(x.numerator)*(d//x.denominator) for x in xs));return F(n,d)
def symbolic(x,f,lift=False):
    # x contains state variables and the independent time at its END.
    pset=set(x);L=len(x)
    terms={};latt=defaultdict(list);phase=set();one=sp.Integer(1)
    for q in f:
        if any(z.exp.is_Integer is not True and z.base.free_symbols&pset for z in q.atoms(sp.Pow)):declined('algebraic or noninteger state power')
        for t in q.atoms(sp.Function):
            fn=t.func
            if fn not in (sp.sin,sp.cos,sp.exp,sp.tan,sp.cosh,sp.sinh,sp.tanh):declined('piecewise or unsupported function')
            if t in terms:continue
            kind='H' if fn in (sp.sin,sp.cos,sp.tan) else 'E'
            try:pol=sp.Poly(t.args[0],*x)
            except PolynomialError:declined('non-affine composition')
            if pol.total_degree()>1:declined('non-affine exponent')
            rs=[pol.coeff_monomial(v) for v in x]+[pol.coeff_monomial(one)]
            co=[]
            for j,r in enumerate(rs):
                if r==0:continue
                m,b=ab(r)
                if j==L and b=='pi':
                    if kind!='H' or m.denominator not in (1,2,3,4,6):declined('non-admitted constant phase')
                    co.append((j,m,b));phase.add(m)
                else:
                    latt[kind,j].append((m,b));co.append((j,m,b))
            terms[t]=(kind,co)
    if not terms:declined('no eligible analytic function')
    if any(q.has(sp.E) for q in f):latt['E',L].append((F(1),'one'))
    if not any(j<L for (k,j) in latt):declined('no nonconstant exponential')
    steps={};gen={};subf={};under={}
    for key,v in latt.items():
        ks={t for d,t in v}
        if len(ks)>1:declined('multiple incommensurate real-frequency lattices')
        step=rgcd([d for d,t in v]);steps[key]=step; kind,j=key;sy=sp.Symbol(kind+str(j));gen[key]=sy
        basis=sp.pi if 'pi' in ks else one;w=sp.Rational(step.numerator,step.denominator)*basis*(x[j] if j<L else one)
        under[sy]=sp.exp((sp.I if kind=='H' else one)*w)
    if ('E',L) in latt and any(q.has(sp.E) for q in f):subf[sp.E]=gen['E',L]**int(1/steps['E',L])
    for t,(kind,co) in terms.items():
        z=one
        for j,m,b in co:
            if j==L and b=='pi':z*=sp.expand_complex(sp.exp(sp.I*sp.pi*sp.Rational(m.numerator,m.denominator)))
            else:
                power=m/steps[kind,j];assert power.denominator==1
                if abs(power)>96:declined('frequency-lattice expansion guard')
                z*=gen[kind,j]**power.numerator
        fn=t.func
        subf[t]=z if fn==sp.exp else (z+1/z)/2 if fn in (sp.cos,sp.cosh) else (z-1/z)/(2*(sp.I if kind=='H' else 1)) if fn in (sp.sin,sp.sinh) else (z-1/z)/((sp.I if kind=='H' else 1)*(z+1/z))
    new=[q.xreplace(subf) for q in f]
    # With shifted (constant) exponentials, insist remaining scalar coefficients
    # are algebraic. The constant generators then obey no extra relations by
    # Lindemann-Weierstrass. Nonconstant time/state exponentials need only the
    # elementary independence of exponential polynomials as functions.
    if (('H',L) in gen or ('E',L) in gen) and any(q.has(sp.pi,sp.E) for q in new):declined('unsupported mixed transcendental constants')
    piv=sp.Symbol('constant_pi');haspi=any(q.has(sp.pi) for q in new)
    reduced_input=[q.xreplace({sp.pi:piv}) for q in new] if haspi else new
    allvars=tuple(x)+tuple(dict.fromkeys(gen.values()))+((piv,) if haspi else ());rows=[];has=False
    reduced=[]
    for z in reduced_input:
        if sp.count_ops(z)>900:declined('algebraic size guard')
        cz=sp.cancel(z,extension=True);n,d=cz.as_numer_denom();reduced.append(cz)
        if not (n.free_symbols|d.free_symbols)<=set(allvars):declined('unexpected free parameter')
        pp,qq=sp.Poly(n,*allvars,extension=True),sp.Poly(d,*allvars,extension=True)
        if pp.length()>4000 or qq.length()>4000:declined('support size guard')
        if any(cc.is_algebraic is not True for c0 in (pp,qq) for cc in c0.coeffs()):declined('coefficient not known algebraic')
        row=[]
        for j,X in enumerate(x):
            gE=gen.get(('E',j));gH=gen.get(('H',j));e=int(gE is not None and bool(n.has(gE) or d.has(gE)));h=int(gH is not None and bool(n.has(gH) or d.has(gH)))
            row.append((int(pp.degree(X)) if not pp.is_zero else -1,int(qq.degree(X)),e,h));has|=bool(e or h)
        rows.append(tuple(row))
    if not has:declined('all nonconstant exponential dependence cancelled')
    if lift:return rows,gen,reduced
    d=L-1
    if d<=6:
        def reorder(p):return tuple(tuple(rows[i][j] for j in p)+(rows[i][-1],) for i in p)
        canon=min(reorder(p) for p in itertools.permutations(range(d)))
    else:canon=tuple(sorted((v[i],v[-1],tuple(sorted(v[:i]+v[i+1:-1]))) for i,v in enumerate(rows)))
    # Independent evaluation of original source expressions and exact rational
    # embedding at two generic points. Evaluations are a translation audit,
    # never the mathematical reason two signatures differ.
    good=0;mx=0
    for k in range(3):
        sub={v:sp.Rational((j%5)+k+2,(j%7)+8+2*k) for j,v in enumerate(x)}
        es={g:val.subs(sub).evalf(63) for g,val in under.items()};xx={**sub,**es}
        try:
            er=[]
            for orig,other in zip(f,new):
                u=orig.evalf(50,subs=sub);v=other.evalf(50,subs=xx)
                if u.is_finite is not True or v.is_finite is not True:raise ValueError('pole')
                er.append(float((abs(u-v)/(1+abs(u))).evalf(18)))
            if max(er)>1e-38:declined('translation numerical check')
            mx=max(mx,max(er));good+=1
            if good==2:break
        except (TypeError,ValueError,OverflowError):pass
    if good<2:declined('fewer than two finite probes')
    return hashlib.sha256(repr((d,canon)).encode()).hexdigest()[:24],canon,mx
def inputs():
    rows=C.readj(a.census/'census-results.json.gz')['rows'];extra=C.readj(a.gaps/'census-increment.json.gz');rows+=list(extra['additional'].values())
    atl={s['id']:s for s in C.readj(a.application/'catalog.json')+C.readj(a.census/'earth-manifest.json.gz')+C.readj(a.gaps/'catalog.json')+C.readj(a.gaps/'spatial-manifest.json.gz')}
    tr={};[tr.setdefault(s['model'],s) for s in C.readj(a.trajectory/'cases.json')]
    assert hashlib.sha256(a.wheel.read_bytes()).hexdigest()==C.WHEEL
    with zipfile.ZipFile(a.wheel) as z:
        dd=json.loads(z.read('dysts/data/chaotic_attractors.json'));cc={c.name:c for c in ast.parse(z.read('dysts/flows.py').decode()).body if isinstance(c,ast.ClassDef)}
    def get(r):
        n=r['id'];s=r['study']
        if s=='dysts':return C.catalogue(cc[n],dd[n])
        if s=='trajectory':return C.trajectory(tr[n])
        if s=='DETEST':
            x=C.variables(r['dimension']);return x,C.det(n,x)
        return C.atlas(atl[n])
    return rows,get
def watchdog(s,f):declined('per-entry symbolic-time guard')
def main():
    rows,get=inputs();gr=defaultdict(list)
    for r in rows:gr[r['group']].append(r)
    zz={};siglines=defaultdict(list)
    for n,v in gr.items():
        if any(r['kind']!='unclassified' for r in v):continue
        attempts=[]
        for r in v:
            signal.signal(signal.SIGALRM,watchdog);signal.alarm(8)
            try:
                x,f=get(r);k,canon,e=symbolic(x,f);attempts.append([r['study'],r['id'],'accepted',k,canon,e]);siglines[k].append(r['id']);break
            except (C.Unresolved,TypeError,ValueError,KeyError,ZeroDivisionError,PolynomialError,NotImplementedError,AttributeError) as er:attempts.append([r['study'],r['id'],'not classified',str(er)])
            finally:signal.alarm(0)
        zz[n]=attempts
    prev={r['signature'] for r in rows if 'signature' in r}
    out={'previous_distinct_after_declared_clustering':179,'previous_unclassified':len(zz),'accepted_groups':sum(v[-1][2]=='accepted' for v in zz.values()),'exp_rational_signatures':len(siglines),'combined_distinct':179+len(siglines),'remaining_unclassified':sum(v[-1][2]!='accepted' for v in zz.values()),'examples':dict(siglines),'attempts':zz}
    with gzip.GzipFile(a.out,'wb',mtime=0) as f:f.write(json.dumps(out,separators=(',',':')).encode())
    print({k:q for k,q in out.items() if k not in ('examples','attempts')});print('new templates',dict(siglines));print('excluded',dict(Counter(v[-1][3] for v in zz.values() if v[-1][2]!='accepted')))
if __name__=='__main__':main()
