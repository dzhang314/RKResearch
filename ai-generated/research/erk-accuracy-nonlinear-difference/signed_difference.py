#!/usr/bin/env python3
"""Exact nonlinear signed-difference propagation for stored explicit RK maps.

Uses existing benign model catalogues; no new census credit.
"""
from pathlib import Path
import sys,ast,json,gzip,hashlib,math
from itertools import product,combinations
from collections import Counter,defaultdict
import gmpy2 as G
from flint import arb,fmpq,ctx
import sympy as S
Q=G.mpq
ROOT=Path(__file__).resolve().parent.parent
MEM=ROOT/'erk-accuracy-memory-electrodiffusion-holdout'
ATLAS=ROOT/'erk-accuracy-measures-application-atlas'
HD=ROOT/'erk-accuracy-high-dimensional-holdout'
MIDS=('Classical RK4','Three-eighths RK4','Butcher 5','Cash-Karp 5','Butcher 6','Butcher7','TsitPap8','Curtis8','Sharp9','Feagin10','Ono12','Feagin12-nearby')
MODEL_ATLAS=('coupled-modal-beam','toda-open-four','thermal-nosé-hoover','rosenbrock-gradient','brockett-double-bracket','separate-field-dc-machine','cubic-nls-periodic','cahn-hilliard-periodic','kerr-driven-cavity','capacity-competition','goodwin-wage-employment')
MODEL_HD=('forced-nonlinear-thermoelastic','forced-vorticity-fourier-galerkin')
HIGH_DIM_MIDS=('Classical RK4','Three-eighths RK4','TsitPap8','Curtis8','Feagin10','Ono12')
MODES=('linear16','paired16','naive16','paired0','naive0','exact_residual_paired0','direct16')

def read(p):return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
def cv(q):return arb(fmpq(str(Q(q))))
def ep(a):
    assert a.is_finite()
    m,e=a.man_exp();return Q(str(m))*Q(2)**int(e)

def polynomial_expr(expr,env):
    # Restricted integer/rational symbolic arithmetic on already published DSL.
    def rec(t):
        if isinstance(t,ast.Constant) and type(t.value) is int:return S.Integer(t.value)
        if isinstance(t,ast.Name):return env[t.id]
        if isinstance(t,ast.UnaryOp):
            x=rec(t.operand)
            if isinstance(t.op,ast.USub):return -x
            if isinstance(t.op,ast.UAdd):return x
        if isinstance(t,ast.BinOp):
            a,b=rec(t.left),rec(t.right)
            if isinstance(t.op,ast.Add):return a+b
            if isinstance(t.op,ast.Sub):return a-b
            if isinstance(t.op,ast.Mult):return a*b
            if isinstance(t.op,ast.Div):return a/b
            if isinstance(t.op,ast.Pow) and b.is_Integer:return a**b
        raise ValueError(('nonpolynomial grammar',expr,type(t).__name__))
    return rec(ast.parse(expr,mode='eval').body)

def atlas_model(m):
    variables=S.symbols('x:'+str(len(m['variables'])+1));env=dict(zip(m['variables']+['t'],variables))
    for k,e in m['aux']:env[k]=polynomial_expr(e,env)
    rows=[]
    for e in m['equations']:
        f=S.Poly(polynomial_expr(e,env),*variables,domain=S.QQ)
        # Match published polynomial Program ordering: lexicographic monomial.
        row=[]
        for ex,c in f.terms():
            if c:row.append((str(c),[i for i,n in enumerate(ex) for _ in range(n)]))
        rows.append(sorted(row,key=lambda z:z[1]))
    return dict(id=m['id'],dimension=len(m['variables']),h=m['h'],states=[m['x0']],guards=[],monomials=rows,source_set='atlas')

def inventory():
    models=[dict(m,source_set='memory') for m in read(MEM/'catalog.json')]
    for m in read(ATLAS/'catalog.json'):
        if m['id'] in MODEL_ATLAS:models.append(atlas_model(m))
    for m in read(HD/'catalog.json'):
        if m['id'] in MODEL_HD:models.append(dict(m,states=[m['x0']],guards=[],source_set='highdim'))
    assert len(models)==5+len(MODEL_ATLAS)+len(MODEL_HD)
    return models

class Poly:
    def __init__(self,m):
        self.m=m;self.d=m['dimension']
        self.rows=tuple(tuple((Q(c),tuple(j)) for c,j in row if Q(c)) for row in m['monomials'])
        mons={mon for row in self.rows for c,mon in row}
        mons|={mon[:i] for mon in list(mons) for i in range(1,len(mon))}
        self.mons=tuple(sorted(mons,key=lambda z:(len(z),z)))
        self.guards=[(Q(a['const']),[(i,Q(c))for i,c in a['terms']]) for a in m['guards']]
    def program(self,F):
        return PE(self,F)
    def guard(self,y,ball=False):
        if ball:
            return all(v.is_finite() and abs(v)<2**20 for v in y) and all(cv(a)+sum((cv(c)*y[i] for i,c in r),arb(0))>0 for a,r in self.guards)
        return all(G.is_finite(G.mpfr(v)) and abs(v)<2**20 for v in y) and all(a+sum(c*Q(y[i]) for i,c in r)>0 for a,r in self.guards)

class PE:
    def __init__(self,P,F):
        self.P=P;self.F=F;self.z=F(0);self.o=F(1);self.rows=tuple(tuple((F(c),m)for c,m in r)for r in P.rows)
    def base(self,t,y):
        X=tuple(y)+(t,);v={}
        for m in self.P.mons:
            if not m:v[m]=self.o
            elif len(m)==1:v[m]=X[m[0]]
            elif len(m)==2:v[m]=X[m[0]]*X[m[1]]
            else:v[m]=v[m[:-1]]*X[m[-1]]
        f=tuple(sum((c*v[m] for c,m in r),self.z) for r in self.rows)
        return X,v,f
    def eval(self,t,y):return self.base(t,y)[2]
    def difference(self,base,dt,d,mode):
        X,v,f=base;D=tuple(d)+(dt,)
        if mode=='naive':return sub(f,self.eval(X[-1]-dt,sub(X[:-1],d)))
        w={}
        for m in self.P.mons:
            if not m:w[m]=self.z
            elif len(m)==1:w[m]=D[m[0]]
            else:
                a=w[m[:-1]];b=D[m[-1]]
                # Base minus corrected polynomial; linearized mode omits
                # the quadratic cross term at every product.
                t=v[m[:-1]]*b+a*X[m[-1]]
                w[m]=t-a*b if mode=='paired' else t
        return tuple(sum((c*w[m] for c,m in r),self.z) for r in self.rows)

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def comb(row,K,h,z,d):
    v=[z]*d
    for j,a in enumerate(row):
        if a!=z:v=[x+a*w for x,w in zip(v,K[j])]
    return tuple(h*x for x in v)
def native_trace(P,A,b,t,h,y,q):
    with G.context(precision=q,round=G.RoundToNearest):
        F=G.mpfr;Z=F(0);a=[tuple(map(F,r))for r in A];w=tuple(map(F,b));tt=F(t);hh=F(h);x=tuple(map(F,y));f=P.program(F)
        assert tuple(map(Q,x))==tuple(y)
        U=[];ts=[];K=[]
        if not P.guard(x):raise ArithmeticError('native input guard')
        for r in a:
            v=add(x,comb(r,K,hh,Z,P.d)) if r else x
            if not P.guard(v):raise ArithmeticError('native stage guard/nonfinite/runaway bound')
            ti=tt+hh*sum(r,Z)
            U.append(tuple(map(Q,v)));ts.append(Q(ti));K.append(f.eval(ti,v))
        out=add(x,comb(w,K,hh,Z,P.d))
        if not P.guard(out):raise ArithmeticError('native output guard/nonfinite/runaway bound')
        return tuple(map(Q,out)),U,ts

def stored_step(P,A,b,t,h,x,F,ball=False,guards=True):
    z=F(0);p=P.program(F);a=[tuple(map(F,r))for r in A];w=tuple(map(F,b));hh=F(h);K=[]
    for r,rr in zip(a,A):
        y=add(x,comb(r,K,hh,z,P.d)) if r else x
        if guards and not P.guard(y,ball):raise ArithmeticError('stored stage guard')
        # Exact stored row clocks, rounded only by evaluator precision (or
        # enclosed in directed reference). No native row-sum execution path.
        ti=F(t+h*sum(rr,Q(0)));K.append(p.eval(ti,y))
    out=add(x,comb(w,K,hh,z,P.d))
    if guards and not P.guard(out,ball):raise ArithmeticError('stored output guard')
    return out

def residual_data(P,A,b,t,h,x,out,U,ts,F):
    f=P.program(F);z=F(0);a=[tuple(map(F,r))for r in A];w=tuple(map(F,b));hh=F(h);xx=tuple(map(F,x))
    bases=[f.base(F(ti),tuple(map(F,u))) for ti,u in zip(ts,U)];K=[base[2] for base in bases]
    rs=[sub(sub(tuple(map(F,u)),xx),comb(r,K,hh,z,P.d)) for u,r in zip(U,a)]
    rr=sub(sub(tuple(map(F,out)),xx),comb(w,K,hh,z,P.d))
    # Exact dyadic/rational time difference known from stored clocks and actual
    # native clock, rounded only once by the predictor (no subtraction loss).
    dt=[F(ti-(t+h*sum(r,Q(0))))for ti,r in zip(ts,A)]
    return f,bases,rs,rr,dt,a,w,hh

def propagate(P,data,old,mode,exact_res=None,guards=False,ball=False):
    f,bases,rs,rr,dt,A,b,h=data
    if exact_res is not None:rs,rr=exact_res
    K=[]
    for i,r in enumerate(A):
        d=add(add(old,rs[i]),comb(r,K,h,f.z,P.d))
        if guards and not P.guard(sub(bases[i][0][:-1],d),ball):raise ArithmeticError('corrected stage guard')
        K.append(f.difference(bases[i],dt[i],d,mode))
    return add(add(old,rr),comb(b,K,h,f.z,P.d))

def bounds(v):
    lo=Q(0);hi=Q(0)
    for x in v:
        a,b=ep(x.lower()),ep(x.upper())
        l=Q(0) if a<=0<=b else min(abs(a),abs(b));u=max(abs(a),abs(b))
        lo+=l*l;hi+=u*u
    return lo,hi

def compare(a,b):
    a=list(map(Q,a));b=list(map(Q,b))
    if a[1]<b[0]:return 'smaller'
    if b[1]<a[0]:return 'larger'
    if a[0]==a[1]==b[0]==b[1]:return 'tie'
    return 'unresolved'

def err(pred,truth):
    x=bounds(sub(pred,truth));y=bounds(truth)
    return dict(relative=math.sqrt(float((x[0]+x[1])/(y[0]+y[1]))) if y[0]>0 else None,
                bound=math.sqrt(float(x[1]/y[0])) if y[0]>0 else None,
                cert1pct=bool(y[0]>0 and 10000*x[1]<=y[0]),cert10pct=bool(y[0]>0 and 100*x[1]<=y[0]),
                box=list(map(str,bounds(pred))))

def qstats(x):
    a=sorted(z for z in x if z is not None and math.isfinite(z));n=len(a)
    return dict(n=n,p10=a[(n-1)//10],median=(a[(n-1)//2]+a[n//2])/2,p90=a[9*(n-1)//10],max=a[-1])if n else dict(n=0)

def path(P,A,b,meta,nstep,q,div):
    h=Q(P.m['h'])/div;d=P.d;ctx.prec=448
    with G.context(precision=q,round=G.RoundToNearest):x=tuple(Q(G.mpfr(Q(v)))for v in P.m['states'][0])
    ref=tuple(map(cv,x));cert=tuple(arb(0) for _ in range(d));old={k:tuple(Q(0)for _ in range(d))for k in MODES if k!='direct16'}
    direct=x;checks=Counter();fails=Counter();maxwidth=0.
    for j in range(nstep):
        t=j*h;out,U,ts=native_trace(P,A,b,t,h,x,q)
        data=residual_data(P,A,b,t,h,x,out,U,ts,cv)
        cert=propagate(P,data,cert,'paired',guards=True,ball=True)
        ref=stored_step(P,A,b,t,h,ref,cv,ball=True)
        actual=sub(tuple(map(cv,out)),ref)
        assert all(a.overlaps(b) for a,b in zip(actual,cert))
        checks['independent_stored_path_overlap']+=1
        checks['independent_components_overlap']+=d
        maxwidth=max(maxwidth,max(float(v.rad()) for v in cert))
        # First-step independent exact rational check on moderate charts.
        if j==0 and meta['id']=='Classical RK4' and q==11 and d<=8 and P.m['source_set']=='atlas' and div==1:
            dataq=residual_data(P,A,b,t,h,x,out,U,ts,Q)
            v=propagate(P,dataq,tuple(Q(0)for _ in range(d)),'paired')
            yy=stored_step(P,A,b,t,h,tuple(x),Q,guards=False)
            assert v==sub(out,yy);checks['exact_rational_nonlinear_identity']+=1
        # Exact local residual oracle isolates propagation from residual cancellation.
        dq=residual_data(P,A,b,t,h,x,out,U,ts,Q)
        for bits,names in ((q,('paired0','naive0','exact_residual_paired0')),(q+16,('paired16','linear16','naive16'))):
            with G.context(precision=bits,round=G.RoundToNearest):
                F=G.mpfr;da=residual_data(P,A,b,t,h,x,out,U,ts,F)
                rs=([tuple(map(F,r)) for r in dq[2]],tuple(map(F,dq[3])))
                for k in names:
                    if fails[k]:continue
                    try:
                        mode='linear' if k.startswith('linear') else 'naive' if k.startswith('naive') else 'paired'
                        z=propagate(P,da,tuple(map(F,old[k])),mode,rs if k.startswith('exact_residual') else None)
                        if not all(G.is_finite(v)for v in z):raise ArithmeticError('nonfinite predictor')
                        old[k]=tuple(map(Q,z))
                    except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):fails[k]+=1
        with G.context(precision=q+16,round=G.RoundToNearest):
            try:
                if not fails['direct16']:direct=tuple(map(Q,stored_step(P,A,b,t,h,tuple(map(G.mpfr,direct)),G.mpfr,guards=False)))
            except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):fails['direct16']+=1
        x=out
    old['direct16']=sub(x,direct)
    actual=sub(tuple(map(cv,x)),ref);n0=bounds(actual);cb=bounds(cert)
    vals={k:err(tuple(map(cv,v)),actual)for k,v in old.items()if not fails[k]}
    rad=tuple(cv(ep(v.rad()))for v in cert);m=tuple(cv(ep(v.mid()))for v in cert)
    # A directed relative radius bound: midpoint is inside the Arb ball, and
    # Arb radius may be conservatively large; exact squared norm bounds.
    rr=bounds(rad);relbound=math.sqrt(float(rr[1]/cb[0]))if cb[0]>0 else None
    return dict(model=P.m['id'],source=P.m['source_set'],dim=d,method=meta['id'],p=meta['order'],q=q,div=div,steps=nstep,
                checks=dict(checks),max_certificate_radius=maxwidth,actual_box=list(map(str,n0)),certificate_box=list(map(str,cb)),
                certificate_relative_radius=relbound,certificate_midpoint=err(m,actual),predictions=vals,
                predictor_failures={k:v for k,v in fails.items()if v})

def summary(rows,fail,plans,models,mids):
    checks=Counter();predfail=Counter();ranks=defaultdict(Counter)
    groups=defaultdict(list)
    for r in rows:
        checks.update(r['checks']);predfail.update(r['predictor_failures']);groups[tuple(r[k]for k in ('model','p','q','div'))].append(r)
    for ls in groups.values():
        for a,b in combinations(ls,2):
            t=compare(a['actual_box'],b['actual_box'])
            if t not in ('smaller','larger'):continue
            for key in MODES+('certificate',):
                if key=='certificate':aa,bb=a['certificate_box'],b['certificate_box']
                else:
                    if key not in a['predictions']or key not in b['predictions']:continue
                    aa,bb=a['predictions'][key]['box'],b['predictions'][key]['box']
                z=compare(aa,bb)
                for label in ('all','q'+str(a['q']),a['model'],a['source']):
                    ranks[label+'/'+key]['correct' if z==t else 'unresolved' if z=='unresolved' else 'discordant']+=1
    strata={}
    for label,ls in [('all',rows)]+[(k,[r for r in rows if r['q']==k])for k in (11,24,53,113)]+[(m['id'],[r for r in rows if r['model']==m['id']])for m in models]:
        p={}
        for k in MODES:
            obs=[r['predictions'][k]for r in ls if k in r['predictions']]
            p[k]=dict(relative=qstats(o['relative']for o in obs),cert1pct=sum(o['cert1pct']for o in obs),cert10pct=sum(o['cert10pct']for o in obs),unresolved=sum(o['relative']is None for o in obs),failed=len(ls)-len(obs))
        strata[str(label)]=dict(predictors=p,certificate_radius=qstats(r['certificate_relative_radius']for r in ls))
    detail=json.dumps(dict(records=rows,failures=fail),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    return dict(plans=plans,paths=len(rows),steps=sum(r['steps']for r in rows),models=[dict(id=m['id'],source=m['source_set'],dim=m['dimension'],methods=list(HIGH_DIM_MIDS if m['source_set']=='highdim' and len(mids)>2 else mids))for m in models],methods=mids,
                failures=fail,predictor_failures=dict(predfail),checks=dict(checks),ranks={k:dict(v)for k,v in ranks.items()},strata=strata,
                raw_sha256=hashlib.sha256(detail.encode()).hexdigest())

def main():
    mode=sys.argv[1]if len(sys.argv)>1 else 'tiny'
    ms=inventory();T={r['id']:r for r in read(MEM/'format-tables.json.gz')};M={r['id']:r for r in read(MEM/'methods.json')}
    if mode=='tiny':
        ms=[m for m in ms if m['id'] in ('gle-exponential-memory','coupled-modal-beam')];mids=MIDS[:2];qs=(11,53);divs=(1,)
    else:
        mids=MIDS;qs=(11,24,53,113);divs=(1,2)
        if len(sys.argv)>2:ms=[m for m in ms if m['id']==sys.argv[2]]
    rows=[];fails=[];plans=0
    for m in ms:
        P=Poly(m);block=[];bf=[];np=0
        selected=HIGH_DIM_MIDS if m['source_set']=='highdim' and mode!='tiny' else mids
        for mid,q,div in product(selected,qs,divs):
            np+=1;z=T[mid]['rounded'][str(q)];A=tuple(tuple(map(Q,r))for r in z[0]);b=tuple(map(Q,z[1]))
            try:r=path(P,A,b,M[mid],8*div,q,div);block.append(r)
            except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError)as ex:bf.append(dict(model=m['id'],method=mid,q=q,div=div,error=str(ex)))
        print(json.dumps(dict(model=m['id'],summary=summary(block,bf,np,[m],selected)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
        rows.extend(block);fails.extend(bf);plans+=np
        print('PROGRESS',m['id'],len(block),len(bf),file=sys.stderr,flush=True)
    print(json.dumps(dict(model='all',summary=summary(rows,fails,plans,ms,mids)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
