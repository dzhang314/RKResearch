from methods import *
import systems as S
import json,statistics,math,time
from collections import defaultdict
import numpy as np
from fractions import Fraction as F
from functools import lru_cache
B=Path(__file__).resolve().parent
# Balanced controls from old sample; named/classical/extra-stage new families are held out.
controls=['Heun','Midpoint','RK2 a=2/3','RK2 a=0.01','RK4','RK4 3/8','RK4 a32=1/3','ERK5 u=0.3','ERK5 u=10','ERK5 u=3/10,alpha=1/1500','RK3 a=1/2,b=1','RK3 a=1/3,b=2/3']
suite={**{m:(order(m),methods[m]) for m in controls},**new}
def fast_scores(tab,p):
    A,b=tab;s=len(b);a=np.array(A,float);bb=np.array(b,float);aw=abs(a);bw=abs(bb)
    W=weights(tab)
    errors=np.array([float((W(t)-F(1,fac(t)))/sym(t)) for t in trees(p+1)])
    rel=np.array([float(W(t)*fac(t)-1) for t in trees(p+1)])
    @lru_cache(None)
    def phi(t):
        return np.prod([a@phi(c) for c in t],axis=0) if t else np.ones(s)
    def grad(t):
        G=np.zeros_like(a)
        def back(t,v):
            for i,c in enumerate(t):
                z=v.copy()
                for j,d in enumerate(t):
                    if i!=j:z*=a@phi(d)
                G[:]+=np.outer(z,phi(c))
                back(c,a.T@z)
        back(t,bb)
        return fac(t)*(np.sum(abs(G*a))+np.sum(abs(bb*phi(t))))
    cond=max(grad(t) for n in range(1,p+1) for t in trees(n))
    v=np.ones(s)
    for i in range(s):v[i]+=aw[i,:i]@v[:i]
    # sampled precision-independent approximations for huge denominator periods.
    quant=[]
    for q in range(13,66):
        if q in (24,53):continue
        with gp.context(precision=q):
            br=[gp.mpq(sw.cast(x)) for x in b]
            quant.append(float((sum(br)-1)*2**q))
    return {'order':p,'stages':s,'treeL1':float(np.sum(abs(errors))),'treeLinf':float(max(abs(errors))),'treeL2':float(np.linalg.norm(errors)),'relativeTreeLinf':float(max(abs(rel))),'sumB':float(sum(bw)),'absolutePathMajorant':float(bw@v),'firstPathMoment':float(2*bw@aw@np.ones(s)),'orderCond':float(cond),'quantConsistencyRMSsample':float(np.sqrt(np.mean(np.array(quant)**2)))}
def fast_tab(tab,h):
    A,b=tab
    return tuple(tuple((j,S.cast(v)) for j,v in enumerate(row) if v) for row in A),tuple((i,S.cast(x)) for i,x in enumerate(b) if x),S.cast(h)
def inc(n,t,y):
    A,b,h=t;d=len(y);K=[]
    for row in A:
        v=[gp.mpfr(0)]*d
        for j,a in row:
            for k in range(d):v[k]+=a*K[j][k]
        K.append(S.f(n,tuple(y[k]+h*v[k] for k in range(d))))
    v=[gp.mpfr(0)]*d
    for i,a in b:
        for k in range(d):v[k]+=a*K[i][k]
    return tuple(h*x for x in v)
def trajectory(n,tab,h,x,steps,bits):
    with gp.context(precision=bits):
        t=fast_tab(tab,h);y=tuple(S.cast(v) for v in x);hist=[]
        for _ in range(steps):
            v=inc(n,t,y);y=tuple(a+b for a,b in zip(y,v))
            if any(not gp.is_finite(a) or abs(a)>2**30 for a in y):return None
            hist.append(y)
        return hist
def rounded(tab,bits):
    with gp.context(precision=bits):
        def conv(x):
            r=gp.mpq(S.cast(x));return F(int(r.numerator),int(r.denominator))
        return tuple(tuple(conv(v) for v in row) for row in tab[0]),tuple(conv(v) for v in tab[1])
def nrm(v):return gp.sqrt(sum(x*x for x in v))
def normalized(a,b,den):return float(nrm(tuple(x-y for x,y in zip(a,b)))/den)
def bench():
    data=[];fail=[]
    truths={}
    with gp.context(precision=192):
        for name,domain,h,T,starts in S.specs:
            for k,x in enumerate(starts):
                for div in (1,2):
                    hh=h/div;N=int(T/hh)
                    truths[name,k,div]=[S.exact(name,x,hh*(i+1)) for i in range(N)]
    for m,(p,tab) in suite.items():
        for name,domain,h,T,starts in S.specs:
            for k,x in enumerate(starts):
                for div in (1,2):
                    hh=h/div;N=int(T/hh)
                    ref=trajectory(name,tab,hh,x,N,192)
                    if ref is None:fail.append([m,name,k,div,'ref']);continue
                    true=truths[name,k,div]
                    with gp.context(precision=192):
                        y=tuple(S.cast(v) for v in x);den=nrm(y);fden=nrm(S.f(name,y))*S.cast(hh)
                        tr=[normalized(a,b,den) for a,b in zip(ref,true)]
                        inc_ref=inc(name,fast_tab(tab,hh),y)
                    for bits in (24,53):
                        lo=trajectory(name,tab,hh,x,N,bits)
                        if lo is None:fail.append([m,name,k,div,bits]);continue
                        with gp.context(precision=bits):inc_low=inc(name,fast_tab(tab,hh),tuple(S.cast(v) for v in x))
                        with gp.context(precision=192):
                            ir=inc(name,fast_tab(rounded(tab,bits),hh),y)
                            ro=[normalized(a,b,den) for a,b in zip(lo,ref)]
                            combined=[normalized(a,b,den) for a,b in zip(lo,true)]
                            qc=normalized(ir,inc_ref,fden)*2**bits
                            ar=normalized(inc_low,ir,fden)*2**bits
                            data.append([m,name,domain,k,div,bits,tr[0],max(tr),tr[-1],ro[0],max(ro),ro[-1],combined[-1],qc,ar])
        print(m,flush=True)
        (B/'partial.json').write_text(json.dumps({'data':data,'failures':fail}))
    (B/'broad-results.json').write_text(json.dumps({'data':data,'failures':fail}))
def main():
    scores={m:fast_scores(t,p) for m,(p,t) in suite.items()}
    (B/'broad-scores.json').write_text(json.dumps(scores,indent=2))
    bench()
if __name__=='__main__':main()
