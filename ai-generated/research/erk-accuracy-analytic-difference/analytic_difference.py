#!/usr/bin/env python3
"""Stable finite analytic differences in the exact ERK error recurrence."""
from pathlib import Path
import sys,ast,json,math,gzip,hashlib,importlib.util
from itertools import product
from collections import Counter
import gmpy2 as G
from flint import arb,ctx
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk-accuracy-nonlinear-difference'))
import signed_difference as D
Q=D.Q;cv=D.cv;ep=D.ep
AB=ROOT/'erk-accuracy-analytic-nonpolynomial-holdout'
TB=ROOT/'erk-accuracy-transport-chart-holdout'
sys.path.insert(0,str(AB))
def module(name,path):
    sp=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);return m
AM=module('prior_analytic_models',AB/'models.py')
TM=module('prior_transport_models',TB/'transport_models.py')
MODES=('linear16','paired16','naive16','paired0','naive0','direct16')
MIDS=D.MIDS
IDS=('cart-pole','point-vortex-plane','rosenzweig-macarthur','phase-coupled-ring','sine-gordon-periodic')
def tern(name,x):
    return getattr(x,name)() if isinstance(x,arb) else getattr(G,name)(x)
def nz(x):
    if not(x>0 or x<0):raise ArithmeticError('division denominator not certified nonzero')
def pos(x):
    if not x>0:raise ArithmeticError('analytic positive branch not certified')

class Pair:
    def __init__(self,p,d,F,linear=False):self.p=p;self.d=d;self.F=F;self.linear=linear
    def C(self,x):return x if isinstance(x,Pair) else Pair(self.F(x),self.F(0),self.F,self.linear)
    def new(self,p,d):return Pair(p,d,self.F,self.linear)
    def __add__(s,x):
        t=s.C(x);return s.new(s.p+t.p,s.d+t.d)
    __radd__=__add__
    def __neg__(s):return s.new(-s.p,-s.d)
    def __sub__(s,x):return s+-s.C(x)
    def __rsub__(s,x):return s.C(x)+-s
    def __mul__(s,x):
        t=s.C(x);d=s.p*t.d+t.p*s.d
        if not s.linear:d-=s.d*t.d
        return s.new(s.p*t.p,d)
    __rmul__=__mul__
    def __truediv__(s,x):
        t=s.C(x);nz(t.p);q=t.p if s.linear else t.p-t.d;nz(q)
        return s.new(s.p/t.p,(t.p*s.d-s.p*t.d)/(t.p*q))
    def __rtruediv__(s,x):return s.C(x)/s
    def __pow__(s,n):
        assert isinstance(n,int)
        if n<0:return 1/(s**(-n))
        v=s.C(1);z=s
        while n:
            if n%2:v=v*z
            n//=2
            if n:z=z*z
        return v
    def exp(s):
        p=tern('exp',s.p);d=p*s.d if s.linear else -p*tern('expm1',-s.d)
        return s.new(p,d)
    def log(s):
        pos(s.p);p=tern('log',s.p)
        if s.linear:d=s.d/s.p
        else:
            pos(s.p-s.d);d=-tern('log1p',-s.d/s.p)
        return s.new(p,d)
    def sqrt(s):
        pos(s.p);p=tern('sqrt',s.p);q=p
        if not s.linear:pos(s.p-s.d);q=tern('sqrt',s.p-s.d)
        return s.new(p,s.d/(p+q))
    def sin(s):
        p=tern('sin',s.p)
        d=tern('cos',s.p)*s.d if s.linear else 2*tern('cos',s.p-s.d/2)*tern('sin',s.d/2)
        return s.new(p,d)
    def cos(s):
        p=tern('cos',s.p)
        d=-tern('sin',s.p)*s.d if s.linear else -2*tern('sin',s.p-s.d/2)*tern('sin',s.d/2)
        return s.new(p,d)
    def sinh(s):
        p=tern('sinh',s.p)
        d=tern('cosh',s.p)*s.d if s.linear else 2*tern('cosh',s.p-s.d/2)*tern('sinh',s.d/2)
        return s.new(p,d)
    def cosh(s):
        p=tern('cosh',s.p)
        d=tern('sinh',s.p)*s.d if s.linear else 2*tern('sinh',s.p-s.d/2)*tern('sinh',s.d/2)
        return s.new(p,d)
    def tanh(s):
        p=tern('tanh',s.p);q=s.p if s.linear else s.p-s.d
        d=(s.d if s.linear else tern('sinh',s.d))/(tern('cosh',s.p)*tern('cosh',q))
        return s.new(p,d)

def ordinary(name,x):
    if name in ('sqrt','log'):pos(x)
    return tern(name,x)

class Ops:
    def __init__(self,F,paired=False,linear=False):
        self.F=F;self.paired=paired;self.linear=linear
    def R(self,a,b=1):
        x=self.F(Q(a,b));return Pair(x,self.F(0),self.F,self.linear) if self.paired else x
    def __getattr__(self,k):
        if k not in ('exp','sqrt','sin','cos','log','sinh','cosh','tanh'):raise AttributeError(k)
        return lambda x:getattr(x,k)() if isinstance(x,Pair) else ordinary(k,x if isinstance(x,(G.mpfr,arb)) else self.F(x))

def dsl(m,t,y,o):
    env=dict(zip(m['variables'],y));env['t']=t
    def f(expr):
        def go(z):
            if isinstance(z,ast.Constant) and type(z.value)is int:return o.R(z.value)
            if isinstance(z,ast.Name):return env[z.id]
            if isinstance(z,ast.UnaryOp):
                x=go(z.operand)
                if isinstance(z.op,ast.USub):return -x
                if isinstance(z.op,ast.UAdd):return x
            if isinstance(z,ast.BinOp):
                a=go(z.left)
                if isinstance(z.op,ast.Pow):
                    b=ast.literal_eval(z.right);assert type(b)is int
                    return a**b
                b=go(z.right)
                if isinstance(z.op,ast.Add):return a+b
                if isinstance(z.op,ast.Sub):return a-b
                if isinstance(z.op,ast.Mult):return a*b
                if isinstance(z.op,ast.Div):
                    if not isinstance(b,Pair):nz(b)
                    return a/b
            if isinstance(z,ast.Call) and isinstance(z.func,ast.Name) and len(z.args)==1 and not z.keywords:
                return getattr(o,z.func.id)(go(z.args[0]))
            raise ValueError(('unsupported analytic grammar',m['id'],expr))
        return go(ast.parse(expr,mode='eval').body)
    for k,e in m['aux']:env[k]=f(e)
    return tuple(f(e)for e in m['equations'])

def inventory():
    out=[dict(m,source_set='analytic',nested=False)for m in AM.generate()]
    for m in TM.generate():
        if m['id']!='painleve-ii-log-determinant':
            out.append(dict(m,source_set='transport',nested=not m.get('primary',True)))
    for m in D.read(D.ATLAS/'catalog.json'):
        if m['id'] in IDS:
            out.append(dict(m,dimension=len(m['variables']),states=[m['x0']],guards=[],source_set='atlas-analytic',nested=False))
    return out

class Model:
    def __init__(self,m):
        self.m=m;self.d=m['dimension'];self.guards=[(Q(a['const']),[(i,Q(v))for i,v in a['terms']])for a in m['guards']]
    def field(self,t,y,o):
        k=self.m['id'];s=self.m['source_set']
        if s=='analytic':return AM.field(k,t,y,o)
        if s=='transport':return TM.field(k,t,y,o)
        return dsl(self.m,t,y,o)
    def program(self,F):return AP(self,F)
    def guard(self,y,ball=False):
        if ball:return all(v.is_finite() and abs(v)<2**20 for v in y) and all(cv(a)+sum((cv(c)*y[i]for i,c in r),arb(0))>0 for a,r in self.guards)
        return all(G.is_finite(G.mpfr(v)) and abs(v)<2**20 for v in y) and all(a+sum(c*Q(y[i])for i,c in r)>0 for a,r in self.guards)

class AP:
    def __init__(self,P,F):self.P=P;self.F=F;self.z=F(0);self.O=Ops(F)
    def eval(self,t,y):return tuple(self.P.field(t,y,self.O))
    def base(self,t,y):
        x=tuple(y)+(t,);return x,None,self.eval(t,y)
    def difference(self,base,dt,d,mode):
        X,_,f=base
        if mode=='naive':return D.sub(f,self.eval(X[-1]-dt,D.sub(X[:-1],d)))
        linear=mode=='linear';p=lambda a,b:Pair(a,b,self.F,linear)
        z=self.P.field(p(X[-1],dt),tuple(p(a,b)for a,b in zip(X[:-1],d)),Ops(self.F,True,linear))
        return tuple(v.d if isinstance(v,Pair)else self.z for v in z)

def rup(x):
    return max(abs(ep(x.lower())),abs(ep(x.upper()))) if isinstance(x,arb) else abs(Q(x))
def exprel_pair(z):
    """Near-zero exp integral, exact analytic pair with certified tail in Arb."""
    R=max(rup(z.p),rup(z.p-z.d));b=rup(z.d)
    if R>Q(1,2):raise ValueError('near-zero exprel calibration guard')
    n=1;tol=Q(2)**(-(ctx.prec if isinstance(z.p,arb)else G.get_context().precision)-20)
    while True:
        bt=R**(n+1)/math.factorial(n+2)/(1-R/Q(n+3))
        dt=R**n/math.factorial(n+1)/(1-R/Q(n+2))
        if bt<=tol and dt<=tol:break
        n+=1
    w=z.C(1);s=w
    for j in range(1,n+1):
        w=w*z/j;s=s+w/(j+1)
    if isinstance(z.p,arb):
        return z.new(s.p+cv(-bt).union(cv(bt)),s.d+cv(-b*dt).union(cv(b*dt)))
    return s

def prim_checks():
    ctx.prec=448;N=0;E=0
    for a,d in product((Q(1,4),Q(3,4),Q(2)),(Q(1,8),Q(-1,16),Q(2)**-113,Q(0))):
        z=Pair(cv(a),cv(d),cv)
        for name in ('exp','sqrt','log','sin','cos','sinh','cosh','tanh'):
            v=getattr(z,name)()
            w=ordinary(name,cv(a))-ordinary(name,cv(a-d))
            assert v.d.overlaps(w)
            N+=1
        x=Pair(cv(Q(3,2)),cv(Q(-1,16)),cv)
        w=x/z;assert w.d.overlaps(cv(Q(3,2)/a-(Q(3,2)+Q(1,16))/(a-d)));N+=1
    for a,d in product((Q(0),Q(1,8),Q(-1,8),Q(1,64)),(Q(0),Q(1,64),Q(-1,64),Q(2)**-113)):
        p=Pair(cv(a),cv(d),cv);z=exprel_pair(p);r=1/z
        def exact(x):return cv(x).expm1()/cv(x) if x else arb(1)
        x,y=exact(a),exact(a-d)
        assert z.p.overlaps(x) and z.d.overlaps(x-y) and r.d.overlaps(1/x-1/y);E+=3
    return dict(analytic_primitive_point_identity=N,removable_integral_point_identity=E)

def path(P,A,b,meta,q,div):
    nstep=8*div;h=Q(P.m['h'])/div;d=P.d;ctx.prec=448
    with G.context(precision=q,round=G.RoundToNearest):x=tuple(Q(G.mpfr(Q(v)))for v in P.m['states'][0])
    ref=tuple(map(cv,x));cert=tuple(arb(0)for _ in range(d));old={k:tuple(Q(0)for _ in range(d))for k in MODES if k!='direct16'}
    direct=x;checks=Counter();fails=Counter();maxwidth=0.
    for j in range(nstep):
        t=j*h;out,U,ts=D.native_trace(P,A,b,t,h,x,q)
        data=D.residual_data(P,A,b,t,h,x,out,U,ts,cv)
        cert=D.propagate(P,data,cert,'paired',guards=True,ball=True)
        ref=D.stored_step(P,A,b,t,h,ref,cv,ball=True)
        actual=D.sub(tuple(map(cv,out)),ref)
        assert all(a.overlaps(b)for a,b in zip(actual,cert));checks['independent_stored_path_overlap']+=1;checks['independent_components_overlap']+=d
        maxwidth=max(maxwidth,max(float(v.rad())for v in cert))
        for bits,names in ((q,('paired0','naive0')),(q+16,('paired16','linear16','naive16'))):
            with G.context(precision=bits,round=G.RoundToNearest):
                data=D.residual_data(P,A,b,t,h,x,out,U,ts,G.mpfr)
                for k in names:
                    if fails[k]:continue
                    try:
                        mode='linear'if k.startswith('linear')else'naive'if k.startswith('naive')else'paired'
                        z=D.propagate(P,data,tuple(map(G.mpfr,old[k])),mode)
                        if not all(G.is_finite(v)for v in z):raise ArithmeticError('nonfinite predictor')
                        old[k]=tuple(map(Q,z))
                    except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):fails[k]+=1
        with G.context(precision=q+16,round=G.RoundToNearest):
            try:
                if not fails['direct16']:direct=tuple(map(Q,D.stored_step(P,A,b,t,h,tuple(map(G.mpfr,direct)),G.mpfr,guards=False)))
            except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):fails['direct16']+=1
        x=out
    old['direct16']=D.sub(x,direct);actual=D.sub(tuple(map(cv,x)),ref);n0=D.bounds(actual);cb=D.bounds(cert)
    vals={k:D.err(tuple(map(cv,v)),actual)for k,v in old.items()if not fails[k]}
    rad=tuple(cv(ep(v.rad()))for v in cert);m=tuple(cv(ep(v.mid()))for v in cert);rr=D.bounds(rad)
    return dict(model=P.m['id'],source=P.m['source_set'],dim=d,method=meta['id'],p=meta['order'],q=q,div=div,steps=nstep,
                checks=dict(checks),max_certificate_radius=maxwidth,actual_box=list(map(str,n0)),certificate_box=list(map(str,cb)),
                certificate_relative_radius=math.sqrt(float(rr[1]/cb[0]))if cb[0]>0 else None,certificate_midpoint=D.err(m,actual),predictions=vals,
                predictor_failures={k:v for k,v in fails.items()if v})

def main():
    # Use the same summary and exact squared-norm rank guards as polynomial panel.
    D.MODES=MODES
    prim=prim_checks();print(json.dumps(dict(calibration=prim),sort_keys=True),flush=True)
    mode=sys.argv[1]if len(sys.argv)>1 else 'tiny';ms=inventory();T={r['id']:r for r in D.read(D.MEM/'format-tables.json.gz')};M={r['id']:r for r in D.read(D.MEM/'methods.json')}
    if mode=='tiny':
        ms=[m for m in ms if m['id']in('thermistor-capacitive-feedback','cahn-hilliard-logarithmic','cart-pole')];mids=MIDS[:2];qs=(11,53);divs=(1,)
    else:
        mids=MIDS;qs=(11,24,53,113);divs=(1,2)
        if len(sys.argv)>2:ms=[m for m in ms if m['id']==sys.argv[2]]
    rows=[];fails=[];plans=0
    for m in ms:
        P=Model(m);block=[];bf=[];np=0
        for mid,q,div in product(mids,qs,divs):
            np+=1;z=T[mid]['rounded'][str(q)];A=tuple(tuple(map(Q,r))for r in z[0]);b=tuple(map(Q,z[1]))
            try:r=path(P,A,b,M[mid],q,div);block.append(r)
            except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError)as ex:bf.append(dict(model=m['id'],method=mid,q=q,div=div,error=str(ex)))
        rec=D.summary(block,bf,np,[m],mids);rec['nested_chart']=m['nested']
        print(json.dumps(dict(model=m['id'],summary=rec),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
        rows.extend(block);fails.extend(bf);plans+=np
        print('PROGRESS',m['id'],len(block),len(bf),file=sys.stderr,flush=True)
    rec=D.summary(rows,fails,plans,ms,mids)
    ids={m['id']for m in ms if not m['nested']}
    rec['primary']=D.summary([r for r in rows if r['model']in ids],[r for r in fails if r['model']in ids],sum(len(mids)*len(qs)*len(divs)for m in ms if m['id']in ids),[m for m in ms if m['id']in ids],mids)
    print(json.dumps(dict(model='all',summary=rec),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
