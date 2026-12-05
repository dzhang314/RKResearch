import sys,os,json,math,itertools,statistics
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy.stats import spearmanr
import gmpy2 as gp
base=Path(__file__).resolve().parent
sweep_dir=base.parent/'erk-roundoff-mpfr-precision-sweep'
if not sweep_dir.exists():sweep_dir=base.parent/'rk-roundoff-sweep'
sys.path.insert(0,str(sweep_dir))
import sweep as sw
old=sw.old
methods=dict(old.methods)
for a in [F(-1),F(2,3),F(3,4),F(3,2),F(2),F(10)]: methods[f'RK2 a={a}']=old.two(a)
for a in [F(1,6),F(1,4),F(1,3),F(2,3),F(1),F(2),F(10),F(1,100)]:
    methods[f'RK4 a32={a}']=old.method([[],[F(1,2)],[F(1,2)-a,a],[0,1-1/(2*a),1/(2*a)]],[F(1,6),F(2,3)-1/(6*a),1/(6*a),F(1,6)])
for u,alpha in [(F(1,4),F(1,1000)),(F(1,3),F(1,1000)),(F(3,5),F(1,1000)),(F(3,4),F(1,720)),(F(4,5),F(1,900)),(F(2),F(1,1000)),(F(1,5),F(1,720)),(F(3,10),F(1,1500))]:
    try:methods[f'ERK5 u={u},alpha={alpha}']=old.dp(u,alpha)
    except ZeroDivisionError:pass
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    prev=[t for k in range(1,n) for t in trees(k)]
    def rec(rem,i):
        if not rem:yield ();return
        for j in range(i,len(prev)):
            t=prev[j];k=size(t)
            if k<=rem:
                for tail in rec(rem-k,j):yield (t,)+tail
    return tuple(rec(n-1,0))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*math.prod(map(fac,t))
@lru_cache(None)
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(t.count(x)) for x in set(t))
def weights(tab):
    A,b=tab;s=len(b)
    @lru_cache(None)
    def phi(t):
        return tuple(math.prod(sum(A[i][j]*phi(x)[j] for j in range(s)) for x in t) for i in range(s))
    return lambda t:sum(x*y for x,y in zip(b,phi(t)))
def scores(tab,p):
    A,b=tab;w=weights(tab)
    for n in range(1,p+1):
        assert all(w(t)==F(1,fac(t)) for t in trees(n)),(p,n)
    e=np.array([float((w(t)-F(1,fac(t)))/sym(t)) for t in trees(p+1)])
    rel=np.array([float(w(t)*fac(t)-1) for t in trees(p+1)])
    # canonical condition of all lower-order identities (componentwise relative infinity input);
    # signed gradients, computed exactly over rational numbers.
    s=len(b);keys=[(i,j) for i in range(s) for j in range(i)]+[(s,j) for j in range(s)]
    coeff=[A[i][j] if i<s else b[j] for i,j in keys]
    # forward dual arithmetic, relative perturbations
    def plus(x,y):return (x[0]+y[0],tuple(a+b for a,b in zip(x[1],y[1])))
    def times(x,y):return (x[0]*y[0],tuple(x[0]*b+y[0]*a for a,b in zip(x[1],y[1])))
    zero=(F(0),(F(0),)*len(keys));one=(F(1),zero[1])
    def dv(i,j):
        if (i,j) not in keys:return zero
        k=keys.index((i,j));return coeff[k],tuple(coeff[k] if l==k else F(0) for l in range(len(keys)))
    def sm(seq):
        from functools import reduce
        return reduce(plus,seq,zero)
    def prod(seq):
        from functools import reduce
        return reduce(times,seq,one)
    @lru_cache(None)
    def ph(t):
        return tuple(prod(sm(times(dv(i,j),ph(x)[j]) for j in range(i)) for x in t) for i in range(s))
    kappa=[];normalized=[];krms=[];per_order=[]
    for n in range(1,p+1):
        for t in trees(n):
            g=[float(fac(t)*x) for x in sm(times(dv(s,i),ph(t)[i]) for i in range(s))[1]]
            kappa.append(sum(abs(x) for x in g));normalized.append(kappa[-1]/n);krms.append(math.sqrt(sum(x*x for x in g))/n);per_order.append(n)
    z=-1+np.exp(1j*np.linspace(0,np.pi,4001));aa=np.array(A,float);bb=np.array(b,float)
    Y=np.ones((s,len(z)),complex);Q=np.zeros_like(Y)
    for i in range(s):Y[i]+=z*sum((aa[i,j]*Y[j] for j in range(i)),0)
    for i in reversed(range(s)):Q[i]=z*(bb[i]+sum((aa[j,i]*Q[j] for j in range(i+1,s)),0))
    kapR=abs(z)*sum(abs(bb[i]*Y[i]) for i in range(s))+abs(z)*sum(abs(Q[i]*aa[i,j]*Y[j]) for i in range(s) for j in range(i))
    score,peak=old.score(tab,z)
    return dict(treeL1=float(sum(abs(e))),treeL2=float(np.linalg.norm(e)),treeLinf=float(max(abs(e))),relativeTreeL1=float(sum(abs(rel))),relativeTreeLinf=float(max(abs(rel))),chainError=abs(float(w(next(t for t in trees(p+1) if fac(t)==math.factorial(p+1)))-F(1,math.factorial(p+1)))),orderCond=max(kappa),orderCondL1=sum(kappa),degreeNormalizedCond=max(normalized),degreeNormalizedRMS=max(krms),degreeNormalizedMean=float(np.mean(normalized)),firstOrderCond=float(sum(abs(x) for x in b)),linearCond=float(max(kapR)),stagePeak=float(max(peak)),stageGain=float(max(np.sum(abs(Q),axis=0))),stageGainInf=float(np.max(abs(Q))),weightedResidual=float(max(score)),sumB=float(sum(abs(x) for x in b)),maxA=float(max(abs(x) for row in A for x in row)),sumA=float(max(sum(abs(x) for x in row) for row in A)))
def order(m):return 1 if m=='Euler' else 2 if m in ('Heun','Midpoint') or m.startswith('RK2') else 4 if m.startswith('RK4') else 5
# true-flow local error: high precision RK4 substeps, Richardson in 1/N.
def flow(name,x,h,nlevels=6):
    vals=[]
    for l in range(nlevels):
        n=2**l;t=sw.cast_tableau(methods['RK4'],h/n);y=tuple(sw.cast(v) for v in x)
        for _ in range(n):
            y,why=sw.step(name,t,y)
            if why:raise ValueError((name,why))
        vals.append(y)
        for k in range(l,0,-1):
            r=gp.mpfr(2)**(4+l-k)
            vals[k-1]=tuple((r*a-b)/(r-1) for a,b in zip(vals[k],vals[k-1]))
    return vals[0]
def norm(x):return gp.sqrt(sum(a*a for a in x))
def local():
    out=[]
    # steps normalized to original sweep scale, then h/16 and h/32.
    with gp.context(precision=192):
        for name,h,_,_,_ in sw.specs:
            for j,x in enumerate(sw.initial[name][:8]):
                for scale in (16,32):
                    hh=h/scale;ref=flow(name,x,hh,7);ref0=flow(name,x,hh,6)
                    uncertainty=norm(tuple(a-b for a,b in zip(ref,ref0)))
                    den=norm(tuple(sw.cast(v) for v in x))
                    for m,tab in methods.items():
                        p=order(m);y,why=sw.step(name,sw.cast_tableau(tab,hh),tuple(sw.cast(v) for v in x))
                        if why:continue
                        err=norm(tuple(a-b for a,b in zip(y,ref)))
                        out.append([m,name,j,scale,float(err/den/sw.cast(hh)**(p+1)),float(uncertainty/den/sw.cast(hh)**(p+1)),float(err/den)])
            print('local',name,flush=True)
    return out
def roundoff():
    # expanded method ensemble, 8 starts across each of 17 systems, two precision levels + low.
    out=[]
    for m,tab in methods.items():
        for name,h,steps,_,_ in sw.specs:
            for j,x in enumerate(sw.initial[name][:8]):
                ref,why=sw.solve(name,tab,h,steps,x,192)
                if why:continue
                for bits in (11,24,53):
                    lo,why=sw.solve(name,tab,h,steps,x,bits)
                    if why:out.append([m,name,j,bits,None,None,None,why]);continue
                    e=sw.error_stats(lo,ref,x);out.append([m,name,j,bits,e['first'],e['peak'],e['final'],None])
        print('roundoff',m,flush=True)
    return out
if __name__=='__main__':
    target=Path(__file__).resolve().parent
    scores_all={m:dict(order=order(m),**scores(tab,order(m))) for m,tab in methods.items()}
    (target/'scores.json').write_text(json.dumps(scores_all,indent=2))
    (target/'local.json').write_text(json.dumps(local()))
    (target/'roundoff.json').write_text(json.dumps(roundoff()))
