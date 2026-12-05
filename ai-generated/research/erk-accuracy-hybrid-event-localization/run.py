#!/usr/bin/env python3
"""Frozen event-localization policy experiments, with independent analytic truth."""
from pathlib import Path
import os,sys,json,gzip,math,statistics
from functools import cache
from concurrent.futures import ProcessPoolExecutor
import gmpy2 as G
from models import *
BR=Path(os.getenv('RK_BENCHMARK',BASE.parents[1]/'rk-accuracy-benchmark-lane'))
sys.path.insert(0,str(BR))
from tables import load,table,trees,fac,sym
ALGS=('grid-delay','linear','hermite','re-step','event-oracle')
PHASES=tuple(Q(i,8)for i in range(1,8))
LEVELS=range(4);BITS=192;TOL=Q(1,2**150);FLOOR=2.**-125
COL_LOCAL='model event method level phase policy timeError preRMS postRMS guardResidual rhsCalls rootCalls linearLeading hermiteLeading principalTime twoGradeTime exactBallChord'.split()
COL_GLOBAL='model method level policy events expectedEvents modeCorrect eventMaxError eventRMS finalRMS rhsCalls branchSteps rootCalls maxGuardResidual'.split()
def dump(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with gzip.GzipFile(path,'wb',mtime=0)as f:f.write(json.dumps(data,separators=(',',':'),allow_nan=False).encode())
def read(path):
    with gzip.open(path,'rt')as f:return json.load(f)
def inv():
    M=load()
    def add(n,p,A,b):M[n]=dict(p=p,family=n,group='published',tab=table(A,b))
    add('Heun 2',2,[[],[1]],['1/2','1/2'])
    add('Classical RK4',4,[[],['1/2'],[0,'1/2'],[0,0,1]],['1/6','1/3','1/3','1/6'])
    add('Three-eighths RK4',4,[[],['1/3'],['-1/3',1],[1,-1,1]],['1/8','3/8','3/8','1/8'])
    return M

def rms(a,b):
    with G.context(precision=320):
        return float(G.sqrt(sum((F(z)-F(w))**2 for z,w in zip(a,b))/len(a)))
def difference(a,b):
    with G.context(precision=320):return float(F(a)-F(b))
def linear_comb(y,dy,v):
    return tuple(a+v*b for a,b in zip(y,dy))
def vsub(a,b):return tuple(x-y for x,y in zip(a,b))

class Stepper:
    def __init__(self,s,tab,bits=BITS):
        self.s=s
        with G.context(precision=bits):
            self.A=[[(j,F(a))for j,a in enumerate(row)if a]for row in tab[0]]
            self.b=[(j,F(b))for j,b in enumerate(tab[1])if b]
            self.A=self.A[:1+max(j for j,b in self.b)]
            self.c=[sum((a for j,a in row),F(0))for row in self.A]
        self.rhsCalls=self.steps=self.rootCalls=0
    def field(self,m,t,y):
        self.rhsCalls+=1;return rhs(self.s,m,t,y)
    def step(self,m,t,y,h):
        if not h:return tuple(y)
        K=[];d=len(y);z=F(0)
        def comb(row):
            v=[z]*d
            for j,a in row:v=[b+a*c for b,c in zip(v,K[j])]
            return tuple(h*b for b in v)
        for row,c in zip(self.A,self.c):
            K.append(self.field(m,t+h*c,linear_comb(y,comb(row),F(1)))if row else self.field(m,t,y))
        self.steps+=1
        return linear_comb(y,comb(self.b),F(1))
    def counts(self):return self.rhsCalls,self.steps,self.rootCalls
    def restore(self,c):self.rhsCalls,self.steps,self.rootCalls=c

def root(br,s,m,t,y,z,h,st,kind,tol=Q(TOL)):
    g0=guard(s,m,t,y);g1=guard(s,m,t+h,z)
    assert g0>0 and g1<=0,(s.id,m,'bracket',float(g0),float(g1),float(t),float(h))
    if g1==0:return F(1),z
    dz=vsub(z,y)
    if kind=='linear':
        x=g0/(g0-g1);return x,linear_comb(y,dz,x)
    if kind=='hermite':
        a=st.field(m,t,y);b=st.field(m,t+h,z)
        u=tuple(h*x for x in a)
        v=tuple(3*c-h*(2*d+e)for c,d,e in zip(dz,a,b))
        w=tuple(-2*c+h*(d+e)for c,d,e in zip(dz,a,b))
        def path(x):return tuple(a0+x*(b0+x*(c0+x*d0))for a0,b0,c0,d0 in zip(y,u,v,w))
    elif kind=='re-step':
        def path(x):return st.step(m,t,y,h*x)
    else:raise ValueError(kind)
    a,b=F(0),F(1);fa,fb=g0,g1;px,pg=a,fa;x=g0/(g0-g1);eps=F(tol)
    for it in range(320):
        if not a<x<b or (it%12==11):x=(a+b)/2
        zx=path(x);st.rootCalls+=1;g=guard(s,m,t+x*h,zx)
        if abs(g)<=eps or b-a<=eps:return x,zx
        if g>0:a,fa=x,g
        else:b,fb=x,g
        xx=x-g*(x-px)/(g-pg)if g!=pg else (a+b)/2
        px,pg=x,g
        if not a<xx<b or xx==x:
            xx=(a*fb-b*fa)/(fb-fa)
        if not a<xx<b or xx==x:xx=(a+b)/2
        x=xx
    raise ArithmeticError(('root iterations exhausted',s.id,kind,float(t),float(h)))

def crossing(s,m,t,y,h,z,st,kind):
    if kind=='grid-delay':return F(1),z
    return root((F(0),F(1)),s,m,t,y,z,h,st,kind)

def exact_resid(tab,p):
    A,b=tab;n=len(b)
    @cache
    def ph(t):
        if not t:return (Q(1),)*n
        q=[ap(a)for a in t];return tuple(math.prod(z)for z in zip(*q))
    @cache
    def ap(t):
        v=ph(t);return tuple(sum(a*z for a,z in zip(row,v))for row in A)
    def w(t):return sum(a*v for a,v in zip(b,ph(t)))
    for k in range(1,p+1):
        assert all(w(t)*fac(t)==1 for t in trees(k)),(p,k)
    V=[]
    for k in (p+1,p+2):
        V.append([(w(t)-Q(1,fac(t)))/sym(t)for t in trees(k)])
    assert any(V[0]);return V
def residuals(M):return {n:exact_resid(m['tab'],m['p'])for n,m in M.items()}

def diff_columns(s,m,t,y):
    y=tuple(F(x)for x in y);t=F(t);z=(F(0),)*(len(y)+1)
    f0=rhs(s,m,t,y)
    @cache
    def phi(k):
        if not k:return f0+(F(1),)
        if s.id=='conical-tank-refill':
            a=f0[0];r=F(-3)/2
            for j in range(len(k)):a*= (r-j)/y[0]
            return (a*math.prod(phi(u)[0]for u in k),F(0))
        if len(k)>1:return z
        v=phi(k[0])
        if s.id=='bouncing-ball':return(v[1],F(0),F(0))
        if s.id=='driven-hysteretic-thermostat':
            a=F(1)if m==0 else F(3)/4
            return (a*(v[1]/16-v[0]),F(0))
        return z if m==0 else(v[1],-v[0],F(0))
    g=tuple(F(x)for x in grad(s,m))
    def col(k):return sum(a*v for a,v in zip(g,phi(k)))
    return phi,col
def guard_jet(s,m,t,y,k):
    _,c=diff_columns(s,m,t,y)
    return math.factorial(k)*sum(c(v)/(fac(v)*sym(v))for v in trees(k))

def local_case(s):
    M=inv();R=residuals(M);E,final,md=event_centres(s);rows=[];fails=[]
    kinds=set()
    with G.context(precision=320):
      for i,e in enumerate(E):
        k=e['kind']
        if k in kinds:continue
        kinds.add(k);tau=e['time'];m=e['mode'];ym=e['minus'];yp=e['plus'];mp=e['afterMode']
        t0,y0=(E[i-1]['time'],E[i-1]['plus'])if i else (F(0),tuple(F(a)for a in s.initial))
        slope=guard_jet(s,m,tau,ym,1);acc=guard_jet(s,m,tau,ym,2)
        quarta=guard_jet(s,m,tau,ym,4)
        assert slope<0
        for lev in LEVELS:
          H=F(s.H/2**lev)
          for phase in PHASES:
            a=F(phase);l=tau-a*H;y=flow(s,m,t0,y0,l-t0);he=a*H
            assert rms(flow(s,m,l,y,he),ym)<1e-70
            lin=-acc*a*(1-a)*H**2/(2*slope)
            cub=quarta*a*a*(1-a)**2*H**4/(24*slope)
            ball= a*(1-a)*H**2/(2*(ym[1]+(a-F(1)/2)*H))if s.id=='bouncing-ball'else None
            _,col=diff_columns(s,m,l,y)
            gc={n:[col(t)for t in trees(n)]for n in range(3,11)}
            for name,d in M.items():
                p=d['p'];A=sum(F(r)*v for r,v in zip(R[name][0],gc[p+1]))*he**(p+1)
                B=sum(F(r)*v for r,v in zip(R[name][1],gc[p+2]))*he**(p+2)
                P=-A/slope;P2=-(A+B)/slope
                try:
                    with G.context(precision=BITS):
                        st=Stepper(s,d['tab']);t=F(l);Y=tuple(F(x)for x in y);h=F(H)
                        z=st.step(m,t,Y,h);count=st.counts()
                        if guard(s,m,t,Y)<=0 or guard(s,m,t+h,z)>0:raise ArithmeticError('frozen single crossing not bracketed')
                        for kind in ALGS:
                            if kind=='event-oracle':
                                st.restore((0,0,0));q=F(a);ye=st.step(m,t,Y,h*q)
                            else:
                                st.restore(count);q,ye=crossing(s,m,t,Y,h,z,st,kind)
                            tev=t+h*q;post,newmode=reset(s,m,tev,ye)
                            assert newmode==mp
                            aerr=difference(tev,tau);pr=rms(ye,ym);po=rms(post,yp)
                            rows.append([s.id,k,name,lev,str(phase),kind,aerr,pr,po,
                                float(abs(guard(s,m,tev,ye))),st.rhsCalls,st.rootCalls,
                                float(lin),float(cub),float(P),float(P2),float(ball)if ball is not None else None])
                except (ArithmeticError,AssertionError,ValueError)as er:
                    fails.append([s.id,k,name,lev,str(phase),repr(er)])
    return dict(columns=COL_LOCAL,rows=rows,failures=fails)

def integrate(s,tab,lev,kind,E,exactstate,exactmode,bits=BITS):
    with G.context(precision=bits):
        H=F(s.H/2**lev);T=F(s.T);n=int(Q(s.T)/Q(s.H/2**lev));assert n*H==T
        st=Stepper(s,tab,bits);t=F(0);y=tuple(F(a)for a in s.initial);m=s.mode
        events=[];gmax=0.;ei=0
        for i in range(1,n+1):
            target=i*H
            if kind=='event-oracle':
                while ei<len(E) and F(E[ei]['time'])<=target:
                    e=E[ei];tau=F(e['time']);assert tau>=t and m==e['mode']
                    ye=st.step(m,t,y,tau-t);gmax=max(gmax,float(abs(guard(s,m,tau,ye))))
                    events.append((tau,m));y,m=reset(s,m,tau,ye);t=tau;ei+=1
                y=st.step(m,t,y,target-t);t=target
            else:
                count=0
                while t<target:
                    h=target-t;z=st.step(m,t,y,h)
                    if guard(s,m,target,z)>0:
                        y=z;t=target;break
                    if guard(s,m,t,y)<=0:
                        raise ArithmeticError(('ambiguous starting guard',s.id,m,float(t),float(h)))
                    q,ye=crossing(s,m,t,y,h,z,st,kind)
                    tau=t+q*h
                    if not t<tau<=target:raise ArithmeticError(('no temporal progress',s.id,m,float(tau)))
                    gmax=max(gmax,float(abs(guard(s,m,tau,ye))))
                    events.append((tau,m));y,m=reset(s,m,tau,ye);t=tau;count+=1
                    if count>6:raise ArithmeticError('excess event count in step')
        E0=[(e['time'],e['mode'])for e in E]
        matched=len(events)==len(E0)and all(v==u for (_,v),(_,u) in zip(events,E0))
        errs=[difference(t,u)for (t,v),(u,w)in zip(events,E0)]if matched else None
        errMax=max(map(abs,errs),default=0)if matched else None
        errRMS=math.sqrt(statistics.mean(z*z for z in errs))if errs else 0. if matched else None
        return dict(events=len(events),expectedEvents=len(E0),modeCorrect=int(m==exactmode),
                    eventMaxError=errMax,eventRMS=errRMS,finalRMS=rms(y,exactstate),
                    rhsCalls=st.rhsCalls,branchSteps=st.steps,rootCalls=st.rootCalls,maxGuardResidual=gmax,
                    final=[str(Q(a))for a in y])

def global_case(s):
    M={n:m for n,m in inv().items()if m['group']=='published'}
    E,x,md=event_centres(s);rows=[];fails=[];replay=[]
    for name,m in M.items():
      for lev in LEVELS:
        for kind in ALGS:
            try:
                r=integrate(s,m['tab'],lev,kind,E,x,md)
                rows.append([s.id,name,lev,kind]+[r[k]for k in COL_GLOBAL[4:]])
                if name in ('Classical RK4','Dormand-Prince 65 (6)','Verner 8')and lev==2 and kind in ('hermite','re-step','event-oracle'):
                    rr=integrate(s,m['tab'],lev,kind,E,x,md,256)
                    replay.append([name,lev,kind,rms(list(map(Q,r['final'])),list(map(Q,rr['final'])))])
            except (ArithmeticError,AssertionError,ValueError)as er:
                fails.append([name,lev,kind,repr(er)])
    return dict(columns=COL_GLOBAL,rows=rows,failures=fails,precisionReplay=replay)
def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('task',choices=['freeze','local','global','gather'])
    p.add_argument('--workers',type=int,default=2);p.add_argument('--ids',nargs='*');p.add_argument('--resume',action='store_true');op=p.parse_args()
    if op.task=='freeze':
        M=inv();R=residuals(M)
        d={n:dict(order=m['p'],family=m['family'],group=m['group'],stages=len(m['tab'][1]),
          conventional=[list(map(str,z))for z in R[n]])for n,m in M.items()}
        (BASE/'frozen-methods.json').write_text(json.dumps(d,sort_keys=True,indent=1)+'\n');print(len(d),'methods checked exactly')
    elif op.task in ('local','global'):
        assert (BASE/'frozen-methods.json').is_file()
        S=[s for s in models()if not op.ids or s.id in op.ids]
        fn=local_case if op.task=='local'else global_case
        with ProcessPoolExecutor(max_workers=op.workers)as po:
            fs={s.id:po.submit(fn,s)for s in S if not(op.resume and (BASE/'cache'/f'{s.id}-{op.task}.json.gz').exists())}
            for s in S:
                if s.id not in fs:continue
                z=fs[s.id].result();dump(BASE/'cache'/f'{s.id}-{op.task}.json.gz',z)
                print(s.id,op.task,'rows',len(z['rows']),'failures',len(z['failures']),z['failures'][:3],flush=True)
    else:
        for task in ('local','global'):
            vals={s.id:read(BASE/'cache'/f'{s.id}-{task}.json.gz')for s in models()}
            dump(BASE/f'{task}.json.gz',dict(columns=next(iter(vals.values()))['columns'],
                         rows=[r for z in vals.values()for r in z['rows']],
                         receipts={k:{key:v for key,v in z.items()if key not in ('columns','rows')}for k,z in vals.items()}))
if __name__=='__main__':main()
