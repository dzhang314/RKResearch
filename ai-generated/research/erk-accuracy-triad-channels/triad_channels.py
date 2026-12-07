#!/usr/bin/env python3
"""Separate exact nonlinear arithmetic and coefficient channels for ERK paths."""
from pathlib import Path
import sys,json,math,hashlib,zlib,base64
from itertools import product,combinations
from collections import Counter,defaultdict
import gmpy2 as G
from flint import arb,ctx
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk-accuracy-nonlinear-difference'))
sys.path.insert(0,str(ROOT/'erk-accuracy-analytic-difference'))
import signed_difference as D
import analytic_difference as AD
Q=D.Q;cv=D.cv;ep=D.ep
MIDS=D.MIDS
POLY=('moving-mesh-equidistribution','periodic-ionic-electrodiffusion','coupled-modal-beam','thermal-nosé-hoover','rosenbrock-gradient','separate-field-dc-machine','cahn-hilliard-periodic','forced-nonlinear-thermoelastic')
ANALYTIC=('thermistor-capacitive-feedback','reversible-electrode-capacitance','entropic-transport-dual-flow','cart-pole','point-vortex-plane','rosenzweig-macarthur')
MODES=('triad0','triad16','subtract0','subtract16','coefficient_only0','coefficient_only16','linear16','direct16')
CHANNELS=('arithmetic','coefficient','combined')

def qbox(x):
    return tuple(map(Q,x)) if isinstance(x,list) else (Q(x),Q(x))
def box_sum(xs):
    lo=Q(0);hi=Q(0)
    for a,b in xs:lo+=a;hi+=b
    return lo,hi
def box_scale(x,a):
    a=Q(a);v=[a*x[0],a*x[1]];return min(v),max(v)
def keep_box(x,a):return a-x[1],a-x[0]
def cast_interval(z,F,stats=None,tag=''):
    lo,hi=z;assert lo<=hi
    if F is cv:return cv(lo).union(cv(hi)) if lo!=hi else cv(lo)
    if F is Q:
        assert lo==hi
        return lo
    l,r=F(lo),F(hi)
    if l==r:
        if stats is not None:stats[tag+'_unique']+=1
        return l
    if stats is not None:stats[tag+'_midpoint']+=1
    # Exact algebraic interval is retained for truth/certificate. A midpoint
    # is only an available finite practical approximation if RNE undecidable.
    return F((lo+hi)/2)

class Coeff:
    def __init__(self,z,q,h):
        self.q=q;self.h=h
        Aq,bq=z['rounded'][str(q)];self.Aq=tuple(tuple(map(Q,r))for r in Aq);self.bq=tuple(map(Q,bq))
        a,b=z['intervals'];self.Astar=tuple(tuple(qbox(x)for x in r)for r in a);self.bstar=tuple(qbox(x)for x in b)
        self.dA=tuple(tuple(keep_box(x,y)for x,y in zip(r,s))for r,s in zip(self.Astar,self.Aq))
        self.db=tuple(keep_box(x,y)for x,y in zip(self.bstar,self.bq))
        assert len(self.Aq)==len(self.Astar)==len(self.bq)==len(self.bstar)
        assert all(len(r)==len(s)==i for i,(r,s) in enumerate(zip(self.Aq,self.Astar)))
        self.dc=tuple(box_scale(box_sum(r),h)for r in self.dA)
        self.clock=tuple(box_scale(box_sum(r),h)for r in self.Astar)
        self.rational=all(l==r for row in self.Astar for l,r in row)and all(l==r for l,r in self.bstar)
        self.max_delta_width=max([r-l for row in self.dA for l,r in row]+[r-l for l,r in self.db+self.dc])
    def typed(self,F,stats=None):
        conv=lambda z,tag:cast_interval(z,F,stats,tag)
        ast=tuple(tuple(conv(x,'Astar')for x in r)for r in self.Astar)
        bst=tuple(conv(x,'bstar')for x in self.bstar)
        da=tuple(tuple(conv(x,'deltaA')for x in r)for r in self.dA)
        db=tuple(conv(x,'deltab')for x in self.db)
        dc=tuple(conv(x,'deltac')for x in self.dc)
        return ast,bst,da,db,dc

class Triad:
    """Base, native-minus-stored, stored-minus-intended."""
    def __init__(self,p,a,c,F,linear=False):self.p=p;self.a=a;self.c=c;self.F=F;self.linear=linear
    def C(self,x):
        if isinstance(x,Triad):return x
        if not isinstance(x,(G.mpfr,arb)):x=self.F(x)
        return Triad(x,self.F(0),self.F(0),self.F,self.linear)
    def new(self,p,a,c):return Triad(p,a,c,self.F,self.linear)
    def __add__(s,x):
        t=s.C(x);return s.new(s.p+t.p,s.a+t.a,s.c+t.c)
    __radd__=__add__
    def __neg__(s):return s.new(-s.p,-s.a,-s.c)
    def __sub__(s,x):return s+-s.C(x)
    def __rsub__(s,x):return s.C(x)+-s
    def __mul__(s,x):
        t=s.C(x);a=s.p*t.a+t.p*s.a;c=(s.p-s.a)*t.c+(t.p-t.a)*s.c
        if not s.linear:a-=s.a*t.a;c-=s.c*t.c
        return s.new(s.p*t.p,a,c)
    __rmul__=__mul__
    # Compatibility with the frozen analytic DSL's preliminary scalar
    # denominator guard before __truediv__. It checks the base sign only;
    # both adjacent Pair divisions below independently guard corrected
    # denominators, so no unverified nonzero corrected value is admitted.
    def __gt__(s,x):return s.p>0 if x==0 else NotImplemented
    def __lt__(s,x):return s.p<0 if x==0 else NotImplemented
    def pair(s,c=False):return AD.Pair(s.p-s.a if c else s.p,s.c if c else s.a,s.F,s.linear)
    def __truediv__(s,x):
        t=s.C(x);a=s.pair()/t.pair();c=s.pair(True)/t.pair(True)
        return s.new(a.p,a.d,c.d)
    def __rtruediv__(s,x):return s.C(x)/s
    def __pow__(s,n):
        assert type(n)is int
        if n<0:return 1/(s**(-n))
        w=s.C(1);z=s
        while n:
            if n%2:w=w*z
            n//=2
            if n:z=z*z
        return w
    def __getattr__(s,k):
        if k not in ('exp','sqrt','sin','cos','log','sinh','cosh','tanh'):raise AttributeError(k)
        def f():
            a=getattr(s.pair(),k)();c=getattr(s.pair(True),k)()
            return s.new(a.p,a.d,c.d)
        return f

class TriOps(AD.Ops):
    def R(self,a,b=1):
        x=self.F(Q(a,b));return Triad(x,self.F(0),self.F(0),self.F,self.linear)
    def __getattr__(self,k):
        if k not in ('exp','sqrt','sin','cos','log','sinh','cosh','tanh'):raise AttributeError(k)
        return lambda x:getattr(x,k)() if isinstance(x,Triad)else AD.ordinary(k,self.F(x))

def tripdiff(f,base,ta,da,tc,dc,linear=False):
    X,v,k=base
    if isinstance(f,D.PE):
        A=tuple(da)+(ta,);C=tuple(dc)+(tc,);u={};w={}
        for m in f.P.mons:
            if not m:u[m]=w[m]=f.z
            elif len(m)==1:u[m]=A[m[0]];w[m]=C[m[0]]
            else:
                ap,ax=u[m[:-1]],A[m[-1]];cp,cx=w[m[:-1]],C[m[-1]]
                p,x=v[m[:-1]],X[m[-1]]
                a=p*ax+ap*x;c=(p-ap)*cx+(x-ax)*cp
                if not linear:a-=ap*ax;c-=cp*cx
                u[m]=a;w[m]=c
        rv=lambda tab:tuple(sum((b*tab[m]for b,m in r),f.z)for r in f.rows)
        return rv(u),rv(w)
    F=f.F;p=lambda x,a,c:Triad(x,a,c,F,linear)
    z=f.P.field(p(X[-1],ta,tc),tuple(p(x,a,c)for x,a,c in zip(X[:-1],da,dc)),TriOps(F,True,linear))
    return tuple(x.a if isinstance(x,Triad)else f.z for x in z),tuple(x.c if isinstance(x,Triad)else f.z for x in z)

def triad(P,data,coef,ea,ec,*,linear=False,only=False,guard=False,ball=False):
    f,bases,rs,rr,dta,Aq,bq,h=data
    As,bs,dA,db,dtc=coef
    Ka=[];Kc=[];Kq=[];zero=tuple(f.z for _ in range(P.d))
    cmb=lambda row,K:D.comb(row,K,h,f.z,P.d)
    for i,r in enumerate(Aq):
        da=zero if only else D.add(D.add(ea,rs[i]),cmb(r,Ka))
        dc=D.add(D.add(ec,cmb(dA[i],Kq)),cmb(As[i],Kc))
        if guard:
            ys=D.sub(bases[i][0][:-1],da);yi=D.sub(ys,dc)
            if not P.guard(ys,ball)or not P.guard(yi,ball):raise ArithmeticError('corrected stage domain/runaway guard')
        ka,kc=tripdiff(f,bases[i],f.z if only else dta[i],da,dtc[i],dc,linear)
        Ka.append(ka);Kc.append(kc);Kq.append(D.sub(bases[i][2],ka))
    ea=zero if only else D.add(D.add(ea,rr),cmb(bq,Ka))
    ec=D.add(D.add(ec,cmb(db,Kq)),cmb(bs,Kc))
    return ea,ec

def total_data(P,data,coef):
    """Native-minus-intended combined comparator with accurate coefficient deltas."""
    f,bases,rs,rr,dt,Aq,bq,h=data;As,bs,dA,db,dc=coef
    K=[v[2]for v in bases]
    cmb=lambda r:D.comb(r,K,h,f.z,P.d)
    return f,bases,[D.add(r,cmb(v))for r,v in zip(rs,dA)],D.add(rr,cmb(db)),[a+b for a,b in zip(dt,dc)],As,bs,h

def intended_step(P,C,co,t,y,F,*,ball=False,guard=True,stats=None):
    As,bs,*_=co;hh=F(C.h);p=P.program(F);K=[]
    for row,offset in zip(As,C.clock):
        u=D.add(y,D.comb(row,K,hh,p.z,P.d))if row else y
        if guard and not P.guard(u,ball):raise ArithmeticError('intended stage domain/runaway guard')
        ti=cast_interval((t+offset[0],t+offset[1]),F,stats,'clockstar')
        K.append(p.eval(ti,u))
    out=D.add(y,D.comb(bs,K,hh,p.z,P.d))
    if guard and not P.guard(out,ball):raise ArithmeticError('intended output domain/runaway guard')
    return out

def normbox(v):return list(map(str,D.bounds(v)))
def ivnorm(v):
    lo,hi=D.bounds(v);return cv(lo).sqrt().union(cv(hi).sqrt())
def norm_stats(a,c,t):
    aa,cc,tt=D.bounds(a),D.bounds(c),D.bounds(t)
    a1,c1,t1=ivnorm(a),ivnorm(c),ivnorm(t)
    S=a1+c1;ss=D.bounds([S]);dot=sum((x*y for x,y in zip(a,c)),arb(0))
    sign='positive'if dot>0 else'negative'if dot<0 else'zero'if dot.is_zero()else'unresolved'
    ratio=lambda a,b:math.sqrt(float((a[0]+a[1])/(b[0]+b[1])))if b[0]>0 else None
    return dict(arithmetic=list(map(str,aa)),coefficient=list(map(str,cc)),combined=list(map(str,tt)),
                unsigned=list(map(str,ss)),rss=list(map(str,(aa[0]+cc[0],aa[1]+cc[1]))),
                max=list(map(str,(max(aa[0],cc[0]),max(aa[1],cc[1])))),
                dot_sign=sign,coefficient_over_arithmetic=ratio(cc,aa),combined_over_unsigned=ratio(tt,ss),
                combined_below_both=bool(tt[1]<min(aa[0],cc[0])),half_cancel=bool(4*tt[1]<ss[0]),
                twenty_percent_cancel=bool(25*tt[1]<16*ss[0]),
                coefficient_dominant=bool(cc[0]>aa[1]),arithmetic_dominant=bool(aa[0]>cc[1]))

def make_predictions(a,c):return dict(arithmetic=a,coefficient=c,combined=D.add(a,c))

def path(P,z,meta,q,div):
    nstep=8*div;h=Q(P.m['h'])/div;d=P.d;ctx.prec=448
    C=Coeff(z,q,h);coi=C.typed(cv);checks=Counter();predfail=Counter();roundinfo=Counter()
    with G.context(precision=q,round=G.RoundToNearest):x=tuple(Q(G.mpfr(Q(v)))for v in P.m['states'][0])
    refq=tuple(map(cv,x));refs=refq
    ai=ci=tuple(arb(0)for _ in range(d));zero=tuple(Q(0)for _ in range(d))
    est={k:(zero,zero)for k in ('triad0','triad16','linear16')}
    eonly={k:zero for k in ('coefficient_only0','coefficient_only16')}
    et={k:zero for k in ('subtract0','subtract16')}
    dq=ds=x
    configs={}
    for bits in (q,q+16):
        with G.context(precision=bits,round=G.RoundToNearest):
            st=Counter();configs[bits]=C.typed(G.mpfr,st);roundinfo.update({f'{bits-q}/'+k:v for k,v in st.items()})
    for j in range(nstep):
        t=j*h;out,U,ts=D.native_trace(P,C.Aq,C.bq,t,h,x,q)
        datai=D.residual_data(P,C.Aq,C.bq,t,h,x,out,U,ts,cv)
        ai,ci=triad(P,datai,coi,ai,ci,guard=True,ball=True)
        yc=D.sub(tuple(map(cv,out)),ai)
        if not P.guard(yc,True)or not P.guard(D.sub(yc,ci),True):raise ArithmeticError('certificate output domain/runaway guard')
        refq=D.stored_step(P,C.Aq,C.bq,t,h,refq,cv,ball=True)
        refs=intended_step(P,C,coi,t,refs,cv,ball=True)
        actual_a=D.sub(tuple(map(cv,out)),refq);actual_c=D.sub(refq,refs);actual_t=D.sub(tuple(map(cv,out)),refs)
        for est_i,actual in ((ai,actual_a),(ci,actual_c),(D.add(ai,ci),actual_t)):
            assert all(a.overlaps(b)for a,b in zip(est_i,actual));checks['component_overlaps']+=d
        checks['independent_three_channel_step']+=1
        if j==0 and C.rational and meta['id']in ('Classical RK4','Three-eighths RK4') and q==11 and div==1 and d<=4 and isinstance(P,D.Poly):
            datq=D.residual_data(P,C.Aq,C.bq,t,h,x,out,U,ts,Q);coq=C.typed(Q)
            a,c=triad(P,datq,coq,zero,zero)
            rq=D.stored_step(P,C.Aq,C.bq,t,h,x,Q,guards=False);rs=intended_step(P,C,coq,t,x,Q,guard=False)
            assert a==D.sub(out,rq) and c==D.sub(rq,rs)and D.add(a,c)==D.sub(out,rs);checks['exact_rational_three_channel_step']+=1
        for bits in (q,q+16):
            suffix='0'if bits==q else'16';tr='triad'+suffix;sub='subtract'+suffix;only='coefficient_only'+suffix
            with G.context(precision=bits,round=G.RoundToNearest):
                F=G.mpfr;co=configs[bits]
                data=D.residual_data(P,C.Aq,C.bq,t,h,x,out,U,ts,F)
                for k in (tr,)+(('linear16',)if bits==q+16 else ()):
                    if predfail[k]:continue
                    try:
                        a,c=triad(P,data,co,*[tuple(map(F,v))for v in est[k]],linear=k.startswith('linear'))
                        if not all(G.is_finite(v)for v in a+c):raise ArithmeticError('nonfinite triad')
                        est[k]=tuple(map(Q,a)),tuple(map(Q,c))
                    except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):predfail[k]+=1
                if not predfail[only]:
                    try:
                        _,c=triad(P,data,co,tuple(map(F,zero)),tuple(map(F,eonly[only])),only=True)
                        if not all(G.is_finite(v)for v in c):raise ArithmeticError('nonfinite coeff only')
                        eonly[only]=tuple(map(Q,c))
                    except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):predfail[only]+=1
                if not predfail[sub]and not predfail[tr]:
                    try:
                        v=D.propagate(P,total_data(P,data,co),tuple(map(F,et[sub])),'paired')
                        if not all(G.is_finite(w)for w in v):raise ArithmeticError('nonfinite total')
                        et[sub]=tuple(map(Q,v))
                    except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):predfail[sub]+=1
                elif predfail[tr] and not predfail[sub]:predfail[sub]+=1
        with G.context(precision=q+16,round=G.RoundToNearest):
            if not predfail['direct16']:
                try:
                    dq=tuple(map(Q,D.stored_step(P,C.Aq,C.bq,t,h,tuple(map(G.mpfr,dq)),G.mpfr,guards=False)))
                    st=Counter();ds=tuple(map(Q,intended_step(P,C,configs[q+16],t,tuple(map(G.mpfr,ds)),G.mpfr,guard=False,stats=st)))
                    roundinfo.update({'16/'+k:v for k,v in st.items()})
                except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError):predfail['direct16']+=1
        x=out
    pred={}
    for k,(a,c)in est.items():
        if not predfail[k]:pred[k]=make_predictions(a,c)
    for k,v in et.items():
        tr='triad'+k[len('subtract'):]
        if not predfail[k]and not predfail[tr]:
            a=est[tr][0];pred[k]=dict(arithmetic=a,coefficient=D.sub(v,a),combined=v)
    for k,c in eonly.items():
        if not predfail[k]:pred[k]=dict(coefficient=c)
    if not predfail['direct16']:pred['direct16']=dict(arithmetic=D.sub(x,dq),coefficient=D.sub(dq,ds),combined=D.sub(x,ds))
    actual=dict(arithmetic=D.sub(tuple(map(cv,x)),refq),coefficient=D.sub(refq,refs),combined=D.sub(tuple(map(cv,x)),refs))
    cert=make_predictions(ai,ci)
    # All norm thresholds/ranks exact on interval squared bounds. Printed
    # floating ratios are descriptive approximations to exact bound ratios.
    records={k:{c:{**D.err(tuple(map(cv,v)),actual[c]),
                         'error_box':normbox(D.sub(tuple(map(cv,v)),actual[c]))}
                    for c,v in pred[k].items()}for k in pred}
    certbox={k:normbox(v)for k,v in cert.items()}
    cert_radius={}
    for k,v in cert.items():
        lo,hi=D.bounds(v);rr=D.bounds(tuple(cv(ep(x.rad()))for x in v))
        cert_radius[k]=math.sqrt(float(rr[1]/lo))if lo>0 else None
    return dict(model=P.m['id'],source=P.m['source_set'],dimension=d,method=meta['id'],p=meta['order'],q=q,div=div,steps=nstep,
                rational=C.rational,max_coeff_delta_interval_width=float(C.max_delta_width),rounding=dict(roundinfo),
                checks=dict(checks),predictor_failures={k:v for k,v in predfail.items()if v},
                actual=norm_stats(actual['arithmetic'],actual['coefficient'],actual['combined']),
                certificate_boxes=certbox,certificate_relative_radius=cert_radius,predictions=records)

def summary(rows,fail,plans,ms,mids):
    checks=Counter();pf=Counter();rounding=Counter();sign=Counter();st=Counter();groups=defaultdict(list);ranks=defaultdict(Counter)
    for r in rows:
        checks.update(r['checks']);pf.update(r['predictor_failures']);rounding.update(r['rounding'])
        sign[r['actual']['dot_sign']]+=1
        for k in ('combined_below_both','half_cancel','twenty_percent_cancel','coefficient_dominant','arithmetic_dominant'):st[k]+=int(r['actual'][k])
        groups[tuple(r[k]for k in ('model','p','q','div'))].append(r)
    for ls in groups.values():
        for a,b in combinations(ls,2):
            for c in CHANNELS:
                t=D.compare(a['actual'][c],b['actual'][c])
                if t not in ('smaller','larger'):continue
                for k in MODES+('certificate',)+(('actual_arithmetic','actual_coefficient','unsigned','rss','max')if c=='combined'else ()):
                    if k=='certificate':A,B=a['certificate_boxes'][c],b['certificate_boxes'][c]
                    elif k in ('actual_arithmetic','actual_coefficient','unsigned','rss','max'):
                        kk=k[len('actual_'):]if k.startswith('actual_')else k;A,B=a['actual'][kk],b['actual'][kk]
                    else:
                        p=a['predictions'].get(k,{});q=b['predictions'].get(k,{})
                        if c not in p or c not in q:continue
                        A,B=p[c]['box'],q[c]['box']
                    z=D.compare(A,B)
                    for l in ('all','q'+str(a['q']),a['model'],a['source']):
                        ranks[l+'/'+c+'/'+k]['correct'if z==t else'unresolved'if z=='unresolved'else'discordant']+=1
    comparisons={}
    pairs=(('triad0','subtract0'),('triad16','subtract16'),('triad16','direct16'),('triad16','linear16'),
           ('triad0','coefficient_only0'),('triad16','coefficient_only16'),('coefficient_only0','direct16'))
    for ka,kb in pairs:
        cts=Counter();rat=[];wins=[]
        for r in rows:
            a=r['predictions'].get(ka,{}).get('coefficient');b=r['predictions'].get(kb,{}).get('coefficient')
            if a is None or b is None:cts['missing']+=1;continue
            z=D.compare(a['error_box'],b['error_box']);cts[z]+=1
            if a['relative']is not None and b['relative']is not None and a['relative']>0:
                ratio=b['relative']/a['relative'];rat.append(ratio)
                if math.isfinite(ratio):
                    wins.append(dict(model=r['model'],method=r['method'],q=r['q'],div=r['div'],ratio=ratio,
                                     first_relative=a['relative'],second_relative=b['relative'],
                                     coefficient_over_arithmetic=r['actual']['coefficient_over_arithmetic']))
        comparisons[ka+'_vs_'+kb]=dict(strict_error_order=dict(cts),second_over_first=D.qstats(rat),
                                       largest_ratio=max(wins,key=lambda x:x['ratio'])if wins else None)
    strata={}
    for label,ls in [('all',rows)]+[('q'+str(q),[r for r in rows if r['q']==q])for q in (11,24,53,113)]+[(m['id'],[r for r in rows if r['model']==m['id']])for m in ms]:
        p={}
        for k in MODES:
            r0={}
            for c in CHANNELS:
                z=[r['predictions'][k][c]for r in ls if k in r['predictions']and c in r['predictions'][k]]
                if not z:continue
                r0[c]=dict(relative=D.qstats(x['relative']for x in z),cert1pct=sum(x['cert1pct']for x in z),
                           cert10pct=sum(x['cert10pct']for x in z),unresolved=sum(x['relative']is None for x in z),failed=len(ls)-len(z))
            p[k]=r0
        strata[label]=dict(predictions=p,coefficient_over_arithmetic=D.qstats(r['actual']['coefficient_over_arithmetic']for r in ls),
                           combined_over_unsigned=D.qstats(r['actual']['combined_over_unsigned']for r in ls),
                           cancellation={k:sum(r['actual'][k]for r in ls)for k in ('combined_below_both','half_cancel','twenty_percent_cancel','coefficient_dominant','arithmetic_dominant')},
                           dot_sign=dict(Counter(r['actual']['dot_sign']for r in ls)),
                           certificate_radius={k:D.qstats(r['certificate_relative_radius'][k]for r in ls)for k in CHANNELS})
    raw=json.dumps(dict(records=rows,failures=fail),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n'
    return dict(plans=plans,paths=len(rows),steps=sum(r['steps']for r in rows),failures=fail,checks=dict(checks),predictor_failures=dict(pf),
                rounding=dict(rounding),max_coeff_delta_interval_width=max((r['max_coeff_delta_interval_width']for r in rows),default=0.),
                dot_sign=dict(sign),cancellation=dict(st),coefficient_prediction_pairs=comparisons,ranks={k:dict(v)for k,v in ranks.items()},strata=strata,
                models=[dict(id=m['id'],source=m['source_set'],dimension=m['dimension'])for m in ms],methods=list(mids),
                raw_sha256=hashlib.sha256(raw.encode()).hexdigest())

def packed(model,v):
    """Compact exact receipt transport. Decompress bytes, verify SHA256."""
    raw=(json.dumps(dict(model=model,summary=v),sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
    return dict(model=model,summary_sha256=hashlib.sha256(raw).hexdigest(),raw_sha256=v['raw_sha256'],
                paths=v['paths'],steps=v['steps'],failures=len(v['failures']),
                encoding='zlib+base64+UTF8',receipt=base64.b64encode(zlib.compress(raw,9)).decode())
def main():
    mode=sys.argv[1]if len(sys.argv)>1 else'tiny'
    ms=[m for m in D.inventory()if m['id']in POLY]+[m for m in AD.inventory()if m['id']in ANALYTIC]
    assert len(ms)==len(POLY)+len(ANALYTIC)
    T={r['id']:r for r in D.read(D.MEM/'format-tables.json.gz')};M={r['id']:r for r in D.read(D.MEM/'methods.json')}
    if mode=='tiny':
        ms=[m for m in ms if m['id']in ('coupled-modal-beam','thermistor-capacitive-feedback')]
        mids=('Classical RK4','Three-eighths RK4','Feagin10');qs=(11,53);divs=(1,)
    else:
        mids=MIDS;qs=(11,24,53,113);divs=(1,2)
        if len(sys.argv)>2:ms=[m for m in ms if m['id']==sys.argv[2]]
    rows=[];fails=[];plans=0
    for m in ms:
        P=D.Poly(m)if m['id']in POLY else AD.Model(m);block=[];bf=[];np=0
        methods=D.HIGH_DIM_MIDS if m['source_set']=='highdim'and mode!='tiny'else mids
        for mid,q,div in product(methods,qs,divs):
            np+=1
            try:r=path(P,T[mid],M[mid],q,div);block.append(r)
            except (ArithmeticError,ValueError,ZeroDivisionError,OverflowError)as e:bf.append(dict(model=m['id'],method=mid,q=q,div=div,error=str(e)))
        print(json.dumps(packed(m['id'],summary(block,bf,np,[m],methods)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
        rows.extend(block);fails.extend(bf);plans+=np
        print('PROGRESS',m['id'],len(block),len(bf),file=sys.stderr,flush=True)
    print(json.dumps(packed('all',summary(rows,fails,plans,ms,mids)),sort_keys=True,separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
