#!/usr/bin/env python3
"""Rigorous Taylor residual/tube certificates for analytic, non-polynomial IVPs.

At an interval center, the coefficient of a formal perturbation in Arb series
arithmetic encloses the corresponding derivative divided by its factorial.
Real Taylor's theorem bounds the residual remainder on each subinterval.
"""
from pathlib import Path
import json,gzip,math
import gmpy2 as G
from flint import fmpq,arb,arb_series,ctx
from models import Ops,field
Q=G.mpq;BASE=Path(__file__).resolve().parent
REF_BITS=320;ARB_BITS=448;DEGREE=48;RESIDUAL_ORDER=36

def read(path):
    p=Path(path);a=p.read_bytes();return json.loads(gzip.decompress(a)if p.suffix=='.gz' else a)
def dump(path,data):
    p=Path(path);a=(json.dumps(data,ensure_ascii=False,allow_nan=False,separators=(',',':'))+'\n').encode()
    if p.suffix=='.gz':
        with gzip.GzipFile(filename=str(p),mode='wb',mtime=0)as f:f.write(a)
    else:p.write_bytes(a)
def cv(x):return arb(fmpq(str(Q(x))))
def ep(z):
    assert z.is_finite()
    m,e=z.man_exp();return Q(str(m))*Q(2)**int(e)
def box(a,b):return cv(a).union(cv(b))
def ub(x):
    assert x.is_finite(),'nonfinite interval derivative/residual'
    return ep(abs(x).upper())
def fc(a,n):return a[n]if isinstance(a,arb_series)else a if n==0 else arb(0)
def constval(x):return x[0]if isinstance(x,arb_series)else x
def exp(x):return x.exp()
def sqrt(x):
    if not constval(x)>0:raise ArithmeticError('sqrt branch not certified positive')
    return x.sqrt()
def sin(x):return x.sin()
def log(x):
    if not constval(x)>0:raise ArithmeticError('log branch not certified positive')
    return x.log()
def os_arb():return Ops(lambda a,b:cv(Q(a,b)),exp,sqrt,sin,log)
def os_mpfr():return Ops(lambda a,b:G.mpfr(Q(a,b)),G.exp,G.sqrt,G.sin,G.log)
def os_float():return Ops(lambda a,b:a/b,math.exp,math.sqrt,math.sin,math.log)
def rms(a,b):return G.sqrt(sum((G.mpfr(x)-G.mpfr(y))**2 for x,y in zip(a,b))/len(a))

class Program:
    def __init__(self,m):
        self.m=m;self.d=m['dimension'];self.key=m['id']
        self.guards=[(g['label'],Q(g['const']),tuple((i,Q(c))for i,c in g['terms']))for g in m['guards']]
    def evaluator(self,cast):
        op=os_mpfr()if cast is G.mpfr else os_arb()
        return lambda t,y:field(self.key,t,y,op)
    def guard(self,y):
        if not all(G.is_finite(G.mpfr(v))for v in y):return False
        return all(c+sum(a*Q(y[i])for i,a in row)>0 for _,c,row in self.guards)
    def ball(self,t,y):return field(self.key,t,y,os_arb())
    def oracle(self,q,t,y):
        # Correctly round the exact mathematical RHS of dyadic stage inputs.
        prev=ctx.prec
        try:
            for bits in (max(128,q+80),256,512,1024,2048):
                if bits<q+20:continue
                ctx.prec=bits;v=self.ball(cv(Q(t)),tuple(cv(Q(z))for z in y));out=[]
                with G.context(precision=q):
                    for w in v:
                        if not w.is_finite():raise ArithmeticError('nonfinite exact RHS')
                        a,b=G.mpfr(ep(w.lower())),G.mpfr(ep(w.upper()))
                        if a!=b:break
                        out.append(a)
                if len(out)==self.d:return tuple(out)
            raise ArithmeticError('exact RHS round-to-nearest not resolved')
        finally:ctx.prec=prev
    def true_series(self,t,y,h,N):
        """Enclosure of the exact analytic flow coefficients through degree N."""
        ctx.cap=N+1;a=[[cv(v)]for v in y];hh=cv(h)
        for k in range(N):
            ts=arb_series([cv(t),hh],prec=k+1)
            f=self.ball(ts,tuple(arb_series(z,prec=k+1)for z in a))
            for z,v in zip(a,f):
                w=hh*fc(v,k)/(k+1);assert w.is_finite();z.append(w)
        return tuple(tuple(z)for z in a)
    def candidate(self,t,y,h,N=DEGREE):
        """Choose dyadic Taylor polynomial centers; certificate below is independent."""
        ctx.cap=N+1;hh=cv(h)
        with G.context(precision=REF_BITS):
            a=[[Q(G.mpfr(v))]for v in y]
            for k in range(N):
                ts=arb_series([cv(t),hh],prec=k+1)
                f=self.ball(ts,tuple(arb_series([cv(v)for v in z],prec=k+1)for z in a))
                for z,v in zip(a,f):
                    w=hh*fc(v,k)/(k+1);assert w.is_finite();z.append(Q(G.mpfr(ep(w.mid()))))
        return a
    @staticmethod
    def polyval(a,x):
        z=arb(0)
        for c in reversed(a):z=z*x+cv(c)
        return z
    def residual_jet(self,t,h,a,center,N):
        ctx.cap=N+1;th=arb_series([center,arb(1)],prec=N+1)
        y=tuple(self.polyval(z,th)for z in a)
        yp=tuple(self.polyval([j*z[j]for j in range(1,len(z))],th)for z in a)
        f=self.ball(cv(t)+cv(h)*th,y)
        return tuple(v-cv(h)*w for v,w in zip(yp,f))
    def residual_bound(self,t,h,a,sub,N=RESIDUAL_ORDER):
        """Real Taylor theorem on each closed subinterval; exact dyadic upper endpoints."""
        eta=Q(0);maxDerivative=Q(0)
        for j in range(sub):
            lo,hi=Q(j,sub),Q(j+1,sub);m=(lo+hi)/2;r=(hi-lo)/2
            c=self.residual_jet(t,h,a,cv(m),N-1)
            I=self.residual_jet(t,h,a,box(lo,hi),N)
            for z,w in zip(c,I):
                rem=ub(fc(w,N));maxDerivative=max(maxDerivative,rem)
                s=sum(ub(fc(z,j))*r**j for j in range(N))+rem*r**N
                eta=max(eta,s)
        return eta,maxDerivative
    def lip_bound(self,t,h,a,tube):
        """Interval first-order dual jets enclose the state Jacobian on the full tube."""
        ctx.cap=2;intervals=[]
        for z in a:
            r=sum(map(abs,z[1:]))+tube;intervals.append(box(z[0]-r,z[0]+r))
        ts=arb_series([box(min(t,t+h),max(t,t+h))],prec=2);row=[Q(0)]*self.d
        for j in range(self.d):
            x=tuple(arb_series([I,arb(int(i==j))],prec=2)for i,I in enumerate(intervals))
            val=self.ball(ts,x)
            for i,z in enumerate(val):row[i]+=ub(fc(z,1))
        return abs(h)*max(row)
    def certificate(self,t,y,h,a,initialRadius):
        t,h=Q(t),Q(h);tube=Q(1,64);start=max(abs(z[0]-Q(v))for z,v in zip(a,y));delta=Q(initialRadius)+start
        L=self.lip_bound(t,h,a,tube);growth=int(G.ceil(2*L))
        # Refine only the derivative-interval partition first. If residual
        # precision is still inadequate, the caller halves the physical step.
        eta=None;deriv=None;selected=None;last=None
        for n in (1,2,4,8,16):
            try:
                e,d=self.residual_bound(t,h,a,n)
                eta,deriv,selected=e,d,n
                if eta<=Q(1,10**55):break
            except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as ex:last=ex
        if eta is None or eta>Q(1,10**55):raise ArithmeticError(('residual bound too large',self.key,float(eta)if eta is not None else str(last)))
        radius=Q(2)**growth*(delta+eta)
        if radius>=tube:raise ArithmeticError(('tube too small',self.key,float(radius)))
        guardLower=None
        for label,c,row in self.guards:
            g=[Q(0)]*len(a[0]);g[0]=c
            for i,b in row:
                for j,v in enumerate(a[i]):g[j]+=b*v
            lower=g[0]-sum(map(abs,g[1:]))-radius*sum(abs(b)for i,b in row)
            if lower<=0:raise ArithmeticError(('reference branch guard',self.key,label,float(lower)))
            guardLower=lower if guardLower is None else min(guardLower,lower)
        rec=dict(t=str(t),h=str(h),residualUpper=str(eta),lipschitzUpper=str(L),growthExponent=growth,
          initialRadius=str(delta),derivativeIntervalUpper=str(deriv),residualSubintervals=selected,
          guardLower=str(guardLower)if guardLower is not None else None)
        end=tuple(sum(z)for z in a)
        with G.context(precision=REF_BITS):v=tuple(Q(G.mpfr(z))for z in end)
        radius+=max(abs(a-b)for a,b in zip(end,v));rec['radiusUpper']=str(radius)
        return v,radius,rec
    def advance(self,t,y,h,rad0=Q(0),depth=0):
        ctx.prec=ARB_BITS;t,h=Q(t),Q(h)
        try:
            a=self.candidate(t,y,h);v,rad,rec=self.certificate(t,y,h,a,rad0);return v,rad,[rec]
        except (ArithmeticError,AssertionError,ValueError,ZeroDivisionError)as e:
            if depth>=5:raise
            v,r,u=self.advance(t,y,h/2,rad0,depth+1);z,w,c=self.advance(t+h/2,v,h/2,r,depth+1)
            return z,w,u+c


def refs_one(m):
    from scipy.integrate import solve_ivp
    import numpy as np
    P=Program(m);H=Q(m['h']);out=[];gross=0.;subcount=0
    for i,x in enumerate(m['states']):
        y=tuple(map(Q,x))
        for d in (1,2,4):
            h=H/d;v,r,c=P.advance(0,y,h);subcount+=len(c)
            sol=solve_ivp(lambda t,z:field(m['id'],t,list(z),os_float()),(0.,float(h)),list(map(float,y)),method='DOP853',rtol=5e-14,atol=1e-16)
            assert sol.success
            dd=float(np.linalg.norm(sol.y[:,-1]-np.array(list(map(float,v))))/math.sqrt(P.d));gross=max(gross,dd)
            assert dd<1e-11*(1+max(map(abs,map(float,v))))
            out.append(dict(state=i,div=d,h=str(h),endpoint=list(map(str,v)),radiusUpper=str(r),certificates=c,dop853=dd))
    y=tuple(map(Q,m['states'][0]));r=Q(0);h=H/2;cc=[]
    for j in range(16):y,r,c=P.advance(j*h,y,h,r);cc+=c
    sol=solve_ivp(lambda t,z:field(m['id'],t,list(z),os_float()),(0.,float(8*H)),list(map(float,map(Q,m['states'][0]))),method='DOP853',rtol=5e-14,atol=1e-16)
    assert sol.success
    dd=float(np.linalg.norm(sol.y[:,-1]-np.array(list(map(float,y))))/math.sqrt(P.d));gross=max(gross,dd)
    assert dd<1e-11*(1+max(map(abs,map(float,y))))
    return dict(id=m['id'],local=out,globalReference=dict(horizon=str(8*H),endpoint=list(map(str,y)),radiusUpper=str(r),certificates=cc,dop853=dd),maxDOP853RMS=gross,localSegments=subcount)

def calibration():
    ctx.prec=ARB_BITS;out=[]
    for m in read(BASE/'calibration-catalog.json'):
        P=Program(m);y=Q(m['states'][0][0]);h=Q(m['h']);v,r,c=P.advance(0,[y],h);x=cv(y);hh=cv(h)
        if m['id']=='control-exponential':truth=(x.exp()+hh).log()
        elif m['id']=='control-reciprocal':truth=(x*x+2*hh).sqrt()
        elif m['id']=='control-sine':truth=2*((x/2).tan()*hh.exp()).atan()
        else:truth=(x.sqrt()+hh/2)**2
        e=ub(truth-cv(v[0]));assert e<=r,(m['id'],float(e),float(r));out.append(dict(id=m['id'],segments=len(c),radiusUpper=str(r),exactFlowDifferenceUpper=str(e),passes=True))
    return out

if __name__=='__main__':
    import argparse,concurrent.futures
    a=argparse.ArgumentParser();a.add_argument('--workers',type=int,default=2);a.add_argument('--ids',nargs='*');args=a.parse_args()
    controls=calibration();dump(BASE/'calibration-checks.json',controls);print('controls',[(r['id'],float(Q(r['radiusUpper'])))for r in controls],flush=True)
    M=[m for m in read(BASE/'catalog.json')if not args.ids or m['id']in args.ids];out=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers)as po:
        fs=[po.submit(refs_one,m)for m in M]
        for f in fs:
            z=f.result();out.append(z);print(z['id'],'local max radius',max(float(Q(r['radiusUpper']))for r in z['local']),'global radius',float(Q(z['globalReference']['radiusUpper'])),'local segments',z['localSegments'],'global segments',len(z['globalReference']['certificates']),'DOP853',z['maxDOP853RMS'],flush=True)
    dump(BASE/'references.json.gz',out)
