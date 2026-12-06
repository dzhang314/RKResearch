#!/usr/bin/env python3
"""Fixed-step MPFR and exact signed-series comparison on the frozen holdout."""
from pathlib import Path
import argparse,json,math,time
from concurrent.futures import ProcessPoolExecutor
from program import *
BITS=(11,24,53,113);HI=320

def qt(z):return (tuple(tuple(Q(a)for a in r)for r in z[0]),tuple(Q(a)for a in z[1]))
def ball_coef(z):return cv(z)if isinstance(z,str)else cv(z[0]).union(cv(z[1]))
def bt(z):return (tuple(tuple(ball_coef(a)for a in r)for r in z[0]),tuple(ball_coef(a)for a in z[1]))

def stepper(P,T,bits,oracle=False,physical_mode=False):
    A,b=T
    with G.context(precision=bits):
        F=G.mpfr;zero=F(0)
        a=tuple(tuple((j,F(v))for j,v in enumerate(r)if v)for r in A)
        w=tuple((j,F(v))for j,v in enumerate(b)if v)
        # A stage with no nonzero output can still feed a later used stage.
        n=len(b);field=P.evaluator(Q if oracle else F)
        if physical_mode:
            from models import physical
            def field(t,y):
                R=Q if oracle else lambda a,b:F(a)/F(b)
                return physical(P.m['id'],t,y,R)
        def f(t,y):
            if oracle:return tuple(F(v)for v in field(Q(t),tuple(map(Q,y))))
            return field(t,y)
    def step(t,y,h):
        with G.context(precision=bits):
            F=G.mpfr;t=F(t);h=F(h);y=tuple(map(F,y));K=[];bad=not P.guard(y)
            def comb(row):
                z=[zero]*P.d
                for j,v in row:z=[q+v*x for q,x in zip(z,K[j])]
                return tuple(h*x for x in z)
            for r in a:
                u=tuple(x+q for x,q in zip(y,comb(r)))if r else y
                if not P.guard(u):bad=True
                c=sum((v for j,v in r),zero);K.append(f(t+h*c,u))
            delta=comb(w);out=tuple(x+q for x,q in zip(y,delta));bad|=not P.guard(out)
            if not all(G.is_finite(x)for x in (*delta,*out)):raise ArithmeticError('nonfinite stage result')
            return delta,out,bad
    return step

def ball_step(P,T,y,h,t):
    A,b=T;F=P.evaluator(cv);K=[];zero=arb(0)
    def cmb(row):
        z=[zero]*P.d
        for j,v in enumerate(row):
            if not v.is_zero():z=[a+v*w for a,w in zip(z,K[j])]
        return tuple(h*a for a in z)
    for row in A:
        z=tuple(a+b for a,b in zip(y,cmb(row)));c=sum(row,zero);K.append(F(t+h*c,z))
    return cmb(b)

def signed(P,T,y,p,truth,q=None):
    N=p+2 if q is None else 3;ctx.cap=N+1
    Y=tuple(arb_series([cv(v)],prec=N+1)for v in y);h=arb_series([0,1],prec=N+1)
    Z=ball_step(P,T,Y,h,arb(0))
    a=[tuple(z[n]-cv(w[n])for z,w in zip(Z,truth))for n in range(1,N+1)]
    if q is None:
        check=sum(1 for n in range(p)for x in a[n]if x.contains(0))
        assert check==p*P.d,('signed lower-grade check',P.m['id'],p,check)
        return a[p],a[p+1],check
    return a

def nb(v):
    d=len(v);c=math.sqrt(sum(float(x.mid())**2 for x in v)/d);r=math.sqrt(sum(float(x.rad())**2 for x in v)/d)
    if not math.isfinite(c+r):raise ArithmeticError('nonfinite signed norm')
    return [c,r]if c>10*r else [None,r]

def context(P,y):
    y=tuple(map(Q,y));f=P.evaluator(Q)(Q(0),y);D=[];x=y+(Q(0),)
    for row in P.rows:
        d=[Q(0)]*P.d
        for c,m in row:
            for j,i in enumerate(m):
                if i<P.d:d[i]+=c*math.prod(x[a]for k,a in enumerate(m)if k!=j)
        D.append(d)
    f2=sum(a*a for a in f);assert f2>0
    rho=sum((a*y[j])**2 for row in D for j,a in enumerate(row))/f2
    return float(rho),math.sqrt(float(f2/P.d))

def err(a,b):return float(rms(tuple(G.mpfr(x)-G.mpfr(y)for x,y in zip(a,b))))
def qstate(y,q):
    with G.context(precision=q):return tuple(Q(G.mpfr(v))for v in y)

def local_one(P,m,T,refs,methods,selector=None):
    ctx.prec=448;H=Q(m['h']);R={(x['state'],x['div']):x for x in refs['local']};out=[];fail=[];signedChecks=0;ballmax=0.;minratio=math.inf
    with G.context(precision=HI):
        for i,ss in enumerate(m['states']):
            y=tuple(map(Q,ss));refsTaylor=P.series(Q(0),y,Q(1),14,Q)
            ctxs={q:(qstate(y,q),context(P,qstate(y,q)))for q in BITS}
            for k,meta in methods.items():
                if selector and k not in selector:continue
                p=meta['order'];Z=T[k];intended=qt(Z['rounded'][str(HI)]);ball=bt(Z['intervals']);steps={q:qt(Z['rounded'][str(q)])for q in BITS}
                a,b,ncheck=signed(P,ball,y,p,refsTaylor);signedChecks+=ncheck
                leak={q:signed(P,bt(Z['rounded'][str(q)]),y,p,refsTaylor,q=q)for q in BITS}
                stepHi=stepper(P,intended,HI);fsteps={q:(stepper(P,steps[q],HI),stepper(P,steps[q],q),stepper(P,steps[q],q,True))for q in BITS}
                for div in (1,2,4):
                    h=H/div;ref=R[i,div];truth=tuple(map(Q,ref['endpoint']));delta=tuple(G.mpfr(v)-G.mpfr(w)for v,w in zip(truth,y));floor=Q(ref['certificate']['radiusUpper'])
                    try:
                        hi,hy,bad=stepHi(Q(0),y,h)
                        if bad:fail.append([k,i,div,'intended','stage/domain guard']);continue
                        tr=err(hi,delta);ratio=tr/float(floor)if floor else math.inf
                        if ratio<=1000:fail.append([k,i,div,'intended','reference floor']);continue
                        minratio=min(minratio,ratio)
                        ex=ball_step(P,ball,tuple(map(cv,y)),cv(h),arb(0));width=max(float(abs(x-cv(Q(v))).upper())for x,v in zip(ex,hi));ballmax=max(ballmax,width)
                        assert width<1e-75*(1+max(map(abs,map(float,y)))) ,(m['id'],k,'intended interval mismatch',width)
                        h0=cv(h);pred=nb(tuple(h0**(p+1)*v for v in a));pred2=nb(tuple(h0**(p+1)*(v+h0*w)for v,w in zip(a,b)))
                        rec=dict(method=k,state=i,div=div,truncation=tr,truthRadius=float(floor),exactStepDifferenceBound=width,principal=pred[0],principalRadius=pred[1],twoGrade=pred2[0],twoGradeRadius=pred2[1],formats={})
                        for q in BITS:
                            try:
                                yq,(rho,slope)=ctxs[q];hs,ls,os=fsteps[q]
                                co,_,bco=hs(0,y,h);ini,_,bin=hs(0,yq,h);lo,outlo,bl=ls(0,yq,h);ora,outora,bo=os(0,yq,h)
                                if bco or bin or bl or bo:fail.append([k,i,div,str(q),'stage/domain guard']);continue
                                lc=err(co,hi);ar=err(lo,ini);ar0=err(ora,ini);total=err(lo,delta)
                                vv=leak[q];lp=nb(tuple(h0*x+h0**2*u+h0**3*v for x,u,v in zip(*vv)))
                                sc=meta['format'][str(q)];kc=math.sqrt(sc['outEnergy']+sc['storeEnergy']+rho*sc['stageEnergy'])
                                den=2.**(-q)*float(h)*slope
                                stored=err(outlo,tuple(G.mpfr(x)+v for x,v in zip(yq,ini)))
                                rec['formats'][str(q)]=dict(coefficient=lc,input=err(ini,co),arithmetic=ar,oracleArithmetic=ar0,
                                   arithmeticNormalized=ar/den,oracleNormalized=ar0/den,totalIncrement=total,storedArithmetic=stored,
                                   storedTotal=err(outlo,truth),signedLeak3=lp[0],signedLeak3Radius=lp[1],rho=rho,Kcontext=kc)
                            except (ArithmeticError,ZeroDivisionError,ValueError)as e:fail.append([k,i,div,str(q),str(e)])
                        out.append(rec)
                    except (ArithmeticError,ZeroDivisionError,ValueError)as e:fail.append([k,i,div,'intended',str(e)])
            print(m['id'],'local state',i,'records',len(out),'failures',len(fail),flush=True)
    return dict(id=m['id'],observations=out,failures=fail,signedLowerComponentsChecked=signedChecks,maxExactIntendedStepBound=ballmax,minTruncationToTruthRadius=minratio)

def traj(step,y,h,n):
    y=tuple(y);bad=False
    for j in range(n):_,y,x=step(j*h,y,h);bad|=x
    return y,bad

def global_one(P,m,T,refs,methods,selector=None):
    H=Q(m['h']);y=tuple(map(Q,m['states'][0]));ref=refs['globalReference'];truth=tuple(map(Q,ref['endpoint']));floor=Q(ref['certificates'][-1]['radiusUpper']);out=[];fail=[];minratio=math.inf
    with G.context(precision=HI):
        for k,meta in methods.items():
            if selector and k not in selector:continue
            Z=T[k];stepHi=stepper(P,qt(Z['rounded'][str(HI)]),HI);steps={q:qt(Z['rounded'][str(q)])for q in BITS}
            fsteps={q:(stepper(P,steps[q],HI),stepper(P,steps[q],q))for q in BITS}
            for div in (1,2):
                h=H/div;n=8*div
                try:
                    hi,bad=traj(stepHi,y,h,n)
                    if bad:fail.append([k,div,'intended','stage/domain guard']);continue
                    tr=err(hi,truth);rat=tr/float(floor)if floor else math.inf
                    if rat<=1000:fail.append([k,div,'intended','reference floor']);continue
                    minratio=min(minratio,rat);rec=dict(method=k,div=div,truncation=tr,truthRadius=float(floor),formats={})
                    for q in BITS:
                        try:
                            hs,ls=fsteps[q];yq=qstate(y,q);co,bc=traj(hs,y,h,n);ini,bi=traj(hs,yq,h,n);lo,bl=traj(ls,yq,h,n)
                            if bc or bi or bl:fail.append([k,div,str(q),'stage/domain guard']);continue
                            rec['formats'][str(q)]=dict(coefficient=err(co,hi),input=err(ini,co),arithmetic=err(lo,ini),total=err(lo,truth))
                        except (ArithmeticError,ZeroDivisionError,ValueError)as e:fail.append([k,div,str(q),str(e)])
                    out.append(rec)
                except (ArithmeticError,ZeroDivisionError,ValueError)as e:fail.append([k,div,'intended',str(e)])
        print(m['id'],'global records',len(out),'failures',len(fail),flush=True)
    return dict(id=m['id'],observations=out,failures=fail,minTruncationToTruthRadius=minratio)

def worker(mode,m,T,r,S,sel):
    P=Program(m);t=time.monotonic();z=(local_one if mode=='local' else global_one)(P,m,T,r,S,sel)
    dump(BASE/'cache'/f'{mode}-{m["id"]}.json.gz',z);print(m['id'],mode,'seconds',round(time.monotonic()-t,2),flush=True);return z['id']

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('mode',choices=['local','global','gather']);a.add_argument('--workers',type=int,default=2);a.add_argument('--ids',nargs='*');a.add_argument('--methods',nargs='*');args=a.parse_args()
    M=read(BASE/'catalog.json');S={m['id']:m for m in read(BASE/'methods.json')};T={z['id']:z for z in read(BASE/'format-tables.json.gz')};R={r['id']:r for r in read(BASE/'references.json.gz')}
    assert set(S)==set(T);(BASE/'cache').mkdir(exist_ok=True)
    if args.mode=='gather':
        for mode in ('local','global'):
            z=[read(BASE/'cache'/f'{mode}-{m["id"]}.json.gz')for m in M]
            dump(BASE/f'{mode}-observations.json.gz',z)
            print(mode,sum(len(v['observations'])for v in z),sum(len(v['failures'])for v in z))
    else:
        with ProcessPoolExecutor(max_workers=args.workers)as po:
            fs=[po.submit(worker,args.mode,m,T,R[m['id']],S,args.methods)for m in M if not args.ids or m['id']in args.ids]
            for f in fs:f.result()
