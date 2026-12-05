#!/usr/bin/env python3
"""Independent application holdout for analytic principal-error predictions."""
from contraction import *
from functools import cache
from concurrent.futures import ProcessPoolExecutor,as_completed
import importlib.util,json,gzip,math,argparse,collections
from run_analytic import norm,dif,lg,lin,cast,stepcheck,roundrep
from newton_map import RESEARCH
from taylor_control import taylor_inc
from core import gzwrite,gzread
ORDERS=(6,7,8,9,12,16);DIVS=(2,32,512);METHODS=('taylor','original','centered')
EARTH=RESEARCH/'erk-accuracy-measures-earth-applications';GAP=RESEARCH/'erk-accuracy-measures-gap-holdout'
sp=importlib.util.spec_from_file_location('earth_holdout_catalog',EARTH/'earth_atlas.py')
mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
S=[dict(s,source_suite='earth')for s in mod.S]+[dict(s,source_suite='gap')for s in json.loads((GAP/'catalog.json').read_text())]
AFFINE={'geoffroy-two-layer-ebm','streeter-phelps-sag','rothc-soil-pools'}

def verify_domain(s,t,y):
    """Reuse physical/smooth-branch guards of the published frozen applications."""
    n=s['id'];stepcheck(y)
    def req(q):
        if not q:raise DomainGuard(n+': published branch guard')
    if n=='stommel-thermohaline':req(y[1]>2*y[0])
    if n=='eisenman-arctic-ice':
        ice,=y;pi=G.const_pi()
        req(ice<0 and (1+G.mpfr(43)/100*G.tanh(25*ice/2))*(1-G.mpfr(3)/2*G.cos(2*pi*t))-G.mpfr(6)/5-G.mpfr(73)/100*G.cos(2*pi*(t-G.mpfr(3)/20))<0)
    if n=='daisyworld':
        black,white=y;alb=G.mpfr(1)/2-black/4+white/4
        tem=G.sqrt(G.sqrt(917*(1-alb)/(G.mpfr(567)/10**10)))-273
        req(black+white<1 and all(abs(G.mpfr(45)/2-tem-20*(alb-v))<G.sqrt(G.mpfr(200000)/653)for v in (G.mpfr(1)/4,G.mpfr(3)/4)))
    if n=='richards-vertical-column':req(all(0<v<1 for v in y))
    if n=='roering-hillslope':req(max(abs(v-w)for v,w in zip((0,)+tuple(y),tuple(y)+(0,)))<1)
    if n=='rate-state-fault':req(min(y)>0)
    if n=='stream-power-incision':req(min(y[0],y[1])>y[2]>y[3]>0)
    if n=='lugre-friction-memory':req(y[1]>0)
    if n in ('capillary-bubble','stefan-moving-front','projected-rank-one-matrix'):req(y[0]>0)
    if n in ('thin-film-mobility','fisher-rao-kl'):req(min(y)>0)
    if n=='noncommuting-matrix-square-root':req(y[0]>0 and y[2]>0 and y[0]*y[2]>y[1]**2)

def refpath(P,s,t,y,h,N,bits,sub):
    with G.context(precision=bits):
        v=tuple(map(G.mpfr,y));tt=G.mpfr(t);hh=G.mpfr(h)/sub
        for j in range(sub):
            verify_domain(s,tt+j*hh,v)
            v=taylor_step(P,tt+j*hh,v,hh,N);verify_domain(s,tt+(j+1)*hh,v)
    return tuple(map(Q,v))

def reference(P,s,t,y,h,target=420):
    attempts=[]
    for sub in (1,2,4,8,16):
        try:
            a=refpath(P,s,t,y,h,64,640,sub);b=refpath(P,s,t,y,h,88,832,2*sub)
            with G.context(precision=256):
                d=norm(dif(a,b));scale=1+norm(b);ratio=d/scale
                attempts.append(dict(sub=[sub,2*sub],log2=lg(ratio)))
                if ratio<G.mpfr(2)**(-target):
                    f=64*d+scale*G.mpfr(2)**-700
                    return b,Q(f),attempts
        except (DomainGuard,OverflowError,ZeroDivisionError)as e:
            attempts.append(dict(sub=[sub,2*sub],guard=str(e)))
    raise DomainGuard('reference convergence unavailable: '+str(attempts))

def independent_reference(s,t,y,h,truth):
    # Independent earlier naive Taylor evaluator with its published logarithm extension.
    import jet
    def log(x):
        if not isinstance(x,jet.J):return G.log(x)
        a=x.a;D=jet.J([(k+1)*a[k+1]for k in range(len(a)-1)]+[0]);q=(D/x).a
        return jet.J([G.log(a[0])]+[q[k-1]/k for k in range(1,len(a))])
    jet.fun['log']=log
    f=jet.compile_model(s)
    for sub in (4,8,16):
        try:
            with G.context(precision=384):
                v=tuple(map(G.mpfr,y));tt=G.mpfr(t);hh=G.mpfr(h)/sub
                for j in range(sub):
                    verify_domain(s,tt+j*hh,v)
                    v=jet.taylor(f,tt+j*hh,v,hh,32)
                    verify_domain(s,tt+(j+1)*hh,v)
                e=norm(dif(tuple(map(Q,v)),truth))/(1+norm(truth))
                if e<G.mpfr(2)**-140:return dict(substeps=sub,log2=lg(e))
        except (DomainGuard,OverflowError,ZeroDivisionError):pass
    raise DomainGuard('independent Taylor cross-check unavailable')

def rounded(y):
    with G.context(precision=16):return tuple(Q(G.mpfr(v))for v in y)
@cache
def terms(p,m):return terminal(p,m)
@cache
def table(p,m):return tableau(p,m)

def predictions(P,s,t,y,p,bits):
    with G.context(precision=bits):
        t=G.mpfr(t);y=tuple(map(G.mpfr,y));verify_domain(s,t,y)
        co=true_coeff(P,t,y,p+1)
        out={'taylor':tuple(-v for v in co[-1])}
        for m in ('original','centered'):
            out[m]=principal(P,t,y,p,terms(p,m),co)
        return {m:tuple(map(Q,v))for m,v in out.items()}

def inc(P,s,t,y,h,p,m,bits):
    try:
        with G.context(precision=bits):
            t=G.mpfr(t);y=tuple(map(G.mpfr,y));h=G.mpfr(h);z=G.mpfr(0);zy=(z,)*P.d
            verify_domain(s,t,y)
            if m=='taylor':
                T=P.tape();val=y;out=zy
                for k in range(p):
                    f=T.push(val,t if k==0 else h if k==1 else z)
                    val=tuple(h*v/(k+1)for v in f);out=vadd(out,val)
            else:
                A,b,ix,c=table(p,m);A,b=cast((A,b),'raw',G.mpfr);c=tuple(map(G.mpfr,c))
                K=[];T=[]
                for i,row in enumerate(A):
                    bi,off,j=ix[i]
                    if not j:T.append(P.tape())
                    V=y if not j else zy
                    if row:V=tuple(u+h*v for u,v in zip(V,lin(row,K,P.d,z)))
                    tc=(t if not j else z)+h*c[i]
                    if not j:verify_domain(s,tc,V)
                    K.append(T[bi].push(V,tc))
                    stepcheck(K[-1])
                out=tuple(h*v for v in lin(b,K,P.d,z))
            verify_domain(s,t+h,vadd(y,out));stepcheck(out)
            return tuple(map(Q,out)),None
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:return None,str(e)

def statrow(actual,truth,coef,h,p,floor,den,cfloor,bits):
    with G.context(precision=256):
        ev=dif(actual,truth);err=norm(ev)
        lead=tuple(h**(p+1)*v for v in coef);pn=norm(lead)
        # Prediction resolution is checked independently at two precisions.
        e_floor=G.mpfr(floor)
        if bits>=576:e_floor+=G.mpfr(2)**(-bits+24)*(1+norm(actual))
        pr_floor=G.mpfr(cfloor)*G.mpfr(h)**(p+1)
        aresolved=err>16*e_floor
        presolved=pn>16*pr_floor
        signed=norm(dif(ev,lead))/err if aresolved else None
        cos=(sum(G.mpfr(a)*G.mpfr(b)for a,b in zip(ev,lead))/(err*pn))if aresolved and presolved else None
        return dict(error=lg(err/den),absoluteError=lg(err),errorFloor=lg(e_floor/den),
          predicted=lg(pn/den),predictionFloor=lg(pr_floor/den),
          actualResolved=bool(aresolved),predictionResolved=bool(presolved),
          vectorDiscrepancy=None if signed is None else float(signed),
          cosine=None if cos is None else max(-1,min(1,float(cos))))

def run_model(i,fresh=False):
    s=S[i];P=AnalyticProgram(s);name=s['id'];path=HERE/f'case-{i:02d}.json.gz'
    if path.exists() and not fresh:
        c=gzread(path);return i,name,len(c['rows']),c['failures']
    H=Q(s['h']);y0=rounded(tuple(map(Q,s['x0'])));rows=[];refs=[];pred=[];fail=[]
    starts=[(Q(0),y0)]
    try:
        a,_,aB=reference(P,s,Q(0),y0,2*H,target=140)
        starts.append((2*H,rounded(a)))
    except (DomainGuard,OverflowError,ZeroDivisionError)as e:fail.append(dict(state=1,stage='initial-state',guard=str(e)))
    for j,(t,y)in enumerate(starts):
        coeff={}
        for p in ORDERS:
            try:
                V=predictions(P,s,t,y,p,448);W=predictions(P,s,t,y,p,576)
                ff={}
                with G.context(precision=256):
                    for m in METHODS:
                        z=64*norm(dif(V[m],W[m]))+(1+norm(W[m]))*G.mpfr(2)**-520
                        ff[m]=Q(z)
                    coeff[p]=(W,ff)
                    pred.append(dict(state=j,p=p,vector={m:list(map(str,W[m]))for m in METHODS},floor={m:str(ff[m])for m in METHODS}))
            except (DomainGuard,OverflowError,ZeroDivisionError)as e:fail.append(dict(state=j,p=p,stage='prediction',guard=str(e)))
        for div in DIVS:
            h=H/div
            try:
                z,f,attempts=reference(P,s,t,y,h);truth=tuple(a-b for a,b in zip(z,y));den=norm(truth)
                if not den:raise DomainGuard('zero reference increment')
                audit=independent_reference(s,t,y,h,z)if j==0 and div==2 else None
                refs.append(dict(state=j,div=div,t=str(t),y=list(map(str,y)),h=str(h),endpoint=list(map(str,z)),floor=str(f),attempts=attempts,independent=audit))
            except (DomainGuard,OverflowError,ZeroDivisionError)as e:
                fail.append(dict(state=j,div=div,stage='reference',guard=str(e)));continue
            for p,(W,cf) in coeff.items():
                for m in METHODS:
                    for bits in ((53,113,576)if div==2 else (576,)):
                        incv,guard0=inc(P,s,t,y,h,p,m,bits)
                        q0=dict(state=j,p=p,div=div,mode=m,bits=bits,guard=guard0)
                        if incv is not None:q0.update(statrow(incv,truth,W[m],h,p,f,den,cf[m],bits))
                        rows.append(q0)
    data=dict(id=name,index=i,source=s['source_suite'],domain=s['domain'],alias=s.get('duplicate_group',name),
        affineControl=name in AFFINE,references=refs,predictions=pred,rows=rows,failures=fail)
    if fresh:return data
    gzwrite(path,data)
    return i,name,len(rows),fail

def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int)
    a=pa.parse_args();inds=a.ids if a.ids else list(range(len(S)))
    for p in ORDERS:
        for m in ('original','centered'):terms(p,m);table(p,m) # initial exact solve, shared on fork
    if a.workers==1:
        for i in inds:print(*run_model(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            L=[ex.submit(run_model,i)for i in inds]
            for f in as_completed(L):print(*f.result(),flush=True)
    cases=[gzread(HERE/f'case-{i:02d}.json.gz')for i in range(len(S))if (HERE/f'case-{i:02d}.json.gz').exists()]
    gzwrite(HERE/'holdout-cells.json.gz',cases)
    print('completed',len(cases),'models',sum(len(c['rows'])for c in cases),'rows',flush=True)
if __name__=='__main__':main()
