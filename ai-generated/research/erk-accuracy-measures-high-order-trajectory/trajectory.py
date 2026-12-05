"""Replay: python trajectory.py truth ; python trajectory.py run ; python summarize.py ."""
import sys,os,math,json,gzip,argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import numpy as np
from scipy.integrate import solve_ivp
from problems import *
from tables import load
PRECS=(11,24,53); REF=192
COLUMNS='problem method grid q horizon steps trunc_first trunc_peak trunc_final coeff_first coeff_peak coeff_final initial_final arithmetic_first arithmetic_peak arithmetic_final total_peak total_final inc_coeff inc_arithmetic closure'.split()
def filename(s):return s['key'].replace('/','_').replace(' ','_')
def dump(path,o):
    path.parent.mkdir(exist_ok=True,parents=True)
    with gzip.GzipFile(path,'wb',mtime=0) as f:f.write(json.dumps(o,separators=(',',':'),allow_nan=False).encode())
def read(path):
    with gzip.open(path,'rt') as f:return json.load(f)
def discrepancy(x,y,sc):return G.sqrt(sum(((a-b)/d)**2 for a,b,d in zip(x,y,sc))/len(x))
def refs(i):
    s=specs[i];m=s['model'];key=filename(s);sc=tuple(map(cast,s.get('scale',[1]*s['dim'])));h=cast(s['base_h'])/2
    # At independent grids use both step halving and degree raising, not the RK family under test.
    if m=='burgers':l0,k0,l1,k1=2,46,4,52
    elif m=='lorenz':l0,k0,l1,k1=2,42,4,54
    else:l0,k0,l1,k1=2,32,4,42
    a=truth(s,176,l0,k0);b=truth(s,240,l1,k1)
    with G.context(precision=240):
        dif=max(float(discrepancy(x,y,sc)) for x,y in zip(a,b))
        fun=rhs(s);x=tuple(map(cast,s['y0']));q=qdef(s)
        if q:
            # Compare series RHS with separate evaluator at an independent, off-trajectory test state.
            v=[z+F(j+1)/64 for j,z in enumerate(x)]
            f0=fun(F(0),v)
            f1=[sum(F(a)*math.prod(v[j] for j in t) for a,t in row) for row in q]
            assert float(discrepancy(f0,f1,sc))<1e-55,(s['key'],f0,f1)
        T=float(max(s['times']));tt=np.linspace(0,T,len(b))
        with G.context(precision=80):
            f2=rhs(s);sol=solve_ivp(lambda t,y:np.array(f2(F(float(t)),tuple(F(float(v)) for v in y)),float),(0,T),np.array(x,float),method='DOP853',rtol=5e-14,atol=5e-16*np.array(sc,float),t_eval=tt)
        assert sol.success
        other=float(np.max(np.sqrt(np.mean(((sol.y.T-np.array(b,float))/np.array(sc,float))**2,axis=1))))
        assert dif<3e-26,(s['key'],dif)
        assert other<1e-8,(s['key'],other)
        dump(B/'cache'/f'{key}.json.gz',[[str(v) for v in y] for y in b])
        return [s['key'],dif,other,len(b),('analytic' if q is None else f'Taylor {l0}x{k0} vs {l1}x{k1}')]

def qtab(tab,q):
    if q is None:return tab
    with G.context(precision=q):return (tuple(tuple(Q(F(v)) for v in row) for row in tab[0]),tuple(Q(F(v)) for v in tab[1]))
def simulate(tab,sp,h,N,bits,x):
    with G.context(precision=bits):
        h=F(h);f=rhs(sp);nonauto=not sp['autonomous'];d=len(x);zero=F(0);y=tuple(F(v) for v in x);ys=[];firstinc=None
        arr=[[(j,F(z)) for j,z in enumerate(rr) if z] for rr in tab[0]]
        b=[(j,F(z)) for j,z in enumerate(tab[1]) if z]
        c=[sum((v for j,v in a),zero) for a in arr];sc=tuple(map(cast,sp.get('scale',[1]*d)))
        # Apply only for output and stages that precede the last used one (no FSAL reuse or dead-tail evaluation).
        nactive=1+max(j for j,z in b);arr=arr[:nactive]
        def comb(row,K):
            v=[zero]*d
            for j,a in row:v=[z+a*u for z,u in zip(v,K[j])]
            return tuple(h*z for z in v)
        for n in range(N):
            K=[];t=n*h
            try:
                for i,row in enumerate(arr):
                    stage=tuple(a+u for a,u in zip(y,comb(row,K))) if row else y
                    K.append(f(t+h*c[i] if nonauto else t,stage))
                dx=comb(b,K);y=tuple(a+u for a,u in zip(y,dx))
                if any(not G.is_finite(z) or abs(z)>D*2**40 for z,D in zip(y,sc)):
                    return ys,firstinc,n+1
            except (ArithmeticError,ValueError):return ys,firstinc,n+1
            if n==0:firstinc=dx
            ys.append(y)
        return ys,firstinc,None
def run(i):
    sp=specs[i];key=sp['key'];names=load()
    rows=[];fail=[];rfile=B/'cache'/f'{filename(sp)}.json.gz'
    with G.context(precision=REF):
        Y=[tuple(map(F,x)) for x in read(rfile)];x=tuple(map(cast,sp['y0']));sc=tuple(map(cast,sp.get('scale',[1]*len(x))));hh=cast(sp['base_h']);norm=lambda z,w:float(discrepancy(z,w,sc))
        for name,m in names.items():
            tab=m['tab']
            for div in (1,2):
                h=hh/div;N=int(max(sp['times'])/h);truths=Y[2//div::2//div]
                high,inc0,blow0=simulate(tab,sp,h,N,REF,x)
                for q in PRECS:
                    rt=qtab(tab,q)
                    with G.context(precision=q):xq=tuple(F(v) for v in x)
                    cf,incC,blowC=simulate(rt,sp,h,N,REF,x)
                    if xq!=x:ic,incI,blowI=simulate(rt,sp,h,N,REF,xq)
                    else:ic,incI,blowI=cf,incC,blowC
                    low,incL,blowL=simulate(rt,sp,h,N,q,xq)
                    for T in sp['times']:
                        k=int(T/h);ss=[(t,n) for t,n in [('reference tableau',blow0),('quantized coefficients',blowC),('rounded initial',blowI),('reduced arithmetic',blowL)] if n is not None and n<=k]
                        if ss:
                            fail.append([key,name,div,q,T,k,ss]);continue
                        a,b,c,d,e=truths[:k],high[:k],cf[:k],ic[:k],low[:k]
                        # Differences telescope as vectors, not as norms. Isolate coefficient, initial, arithmetic effects.
                        dif=lambda X,Z:[norm(x1,z1) for x1,z1 in zip(X,Z)]
                        tr=dif(b,a);co=dif(c,b);ar=dif(e,d);tot=dif(e,a);ini=norm(d[-1],c[-1])
                        close=norm(tuple((ll-ii)+(ii-cc)+(cc-bb)+(bb-aa) for aa,bb,cc,ii,ll in zip(a[-1],b[-1],c[-1],d[-1],e[-1])),tuple(ll-aa for aa,ll in zip(a[-1],e[-1])))
                        rows.append([key,name,div,q,T,k,tr[0],max(tr),tr[-1],co[0],max(co),co[-1],ini,ar[0],max(ar),ar[-1],max(tot),tot[-1],norm(incC,inc0),norm(incL,incI),close])
    dump(B/'cache'/f'run-{filename(sp)}.json.gz',[rows,fail]);return [key,len(rows),len(fail)]
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('what',choices=['truth','run','gather']);p.add_argument('--workers',type=int,default=3);p.add_argument('--cases',type=int,nargs='*');arg=p.parse_args()
    if arg.what in ('truth','run'):
        idx=arg.cases if arg.cases is not None else list(range(len(specs)))
        with ProcessPoolExecutor(max_workers=arg.workers) as pool:
            fn=refs if arg.what=='truth' else run;res=[]
            for row in pool.map(fn,idx):
                print(*row,flush=True);res.append(row)
        if arg.what=='truth' and len(idx)==len(specs):(B/'reference-checks.json').write_text(json.dumps(res,indent=1)+'\n')
    else:
        rows=[];fail=[]
        for s in specs:
            r,f=read(B/'cache'/f'run-{filename(s)}.json.gz');rows.extend(r);fail.extend(f)
        dump(B/'trajectories.json.gz',{'columns':COLUMNS,'data':rows,'failures':fail})
        (B/'cases.json').write_text(json.dumps(specs,indent=1)+'\n')
        print(len(rows),'valid',len(fail),'failed')
