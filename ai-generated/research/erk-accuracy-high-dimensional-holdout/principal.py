#!/usr/bin/env python3
"""Exact polynomial elementary differentials, frozen principal/two-grade and leakage predictions."""
from models import load as cases,Q,BASE
from reference import Polynomial,series,read,dump
from study import load,trees,fac,sym,PREC,BR,rounded
from functools import cache
from collections import defaultdict
from pathlib import Path
import gmpy2 as G
import numpy as np
import math,os,ast,json
F=G.mpfr
S=json.loads((BASE/'scores-frozen.json').read_text())
W=BASE.parents[1];T=Path(os.getenv('RK_THEORY',W/'rk-accuracy-theory-lane'))
CV=Path(os.getenv('RK_COVERAGE',T/'coverage'))
FCT=Path(os.getenv('RK_FACTOR',W/'rk-accuracy-factors-lane'))
PREV=Path(os.getenv('RK_PREV_TRANSFER',FCT/'higher-signed-transfer'/'deliverable'))

def elementary(s,t,y):
    d=s.d;x=tuple(y)+(Q(t),);J=[defaultdict(lambda:Q(0))for _ in x]
    H=[[]for _ in x]
    f=[]
    for i,r in enumerate(s.rows):
        f.append(sum((c*math.prod(x[j]for j in k)for k,c in r.items()),Q(0)))
        for k,c in r.items():
            if len(k)==1:J[i][k[0]]+=c
            elif len(k)==2:
                j,k=k;J[i][j]+=c*x[k];J[i][k]+=c*x[j]
                H[i].append((j,k,c))
    f.append(Q(1))
    J=[[(j,c)for j,c in r.items()if c]for r in J]
    zero=(Q(0),)*(d+1)
    @cache
    def diff(tree):
        if len(tree)==0:return tuple(f)
        if len(tree)>2:return zero
        a=diff(tree[0])
        if not any(a):return zero
        if len(tree)==1:
            return tuple(sum((c*a[j]for j,c in r),Q(0))for r in J)
        b=diff(tree[1])
        if not any(b):return zero
        return tuple(sum((c*(a[j]*b[k]+a[k]*b[j])for j,k,c in r),Q(0))for r in H)
    den=sum(v*v for v in f[:-1])
    rhoX=sum((c*x[j])**2 for r in J[:-1] for j,c in r if j<d)/den
    rhoT=sum((c*t)**2 for r in J[:-1] for j,c in r if j==d)/den
    return diff,rhoX,rhoT,den/d

def rvec(tab,n):
    A,b=tab;s=len(b)
    @cache
    def phi(t):
        if not t:return (Q(1),)*s
        return tuple(math.prod(row)for row in zip(*(ap(c)for c in t)))
    @cache
    def ap(t):
        return tuple(sum(a*v for a,v in zip(row,phi(t)))for row in A)
    return [fac(t)*sum(a*v for a,v in zip(b,phi(t)))-1 for t in trees(n)]

def magnitude(a):
    z=sum(v*v for v in a)/len(a)
    with G.context(precision=160):return float(G.sqrt(F(z)))
def add(a,b,c=Q(1)):return [x+c*y for x,y in zip(a,b)]
def weighted_columns(cols,rr,d):
    a=[Q(0)]*d
    for j,c in cols.items():
        if rr[j]:a=add(a,c,rr[j])
    return a
def branches(t):return int(len(t)>=2)+sum(map(branches,t))
def canonical(t):return tuple(sorted(map(canonical,t),key=repr))

def previous_geometry():
    doc=read(PREV/'holdout-jets.json.gz');missing=read(PREV/'training-missing-jets.json.gz')
    atlas=np.load(CV/'atlas-grams.npz');out={}
    for p in range(5,9):
        ts=list(map(canonical,trees(p+1)));prev=list(map(lambda x:canonical(ast.literal_eval(x)),doc['trees'][str(p)]))
        assert len(ts)==len(prev)==len(set(prev));mp={t:i for i,t in enumerate(prev)}
        idx=[mp[t]for t in ts]
        items=[]
        for item in doc['training']:
            for suff in ('','/1'):
                k=f'p{p}/{item["id"]}{suff}'
                if k in atlas.files:
                    Q0=atlas[k][np.ix_(idx,idx)]
                elif k in missing:
                    L=np.array(missing[k]['relativeMap'])[:,idx];Q0=L.T@L
                else:raise KeyError(k)
                items.append((k,Q0))
        for item in doc['holdout']:
            L=np.array(doc['jets'][item['id']][str(p)]['relativeMap'])[:,idx];items.append((item['id'],L.T@L))
        out[p]=[(name,Q0/np.linalg.norm(Q0))for name,Q0 in items if np.linalg.norm(Q0)>0]
        assert len(out[p])>100,(p,len(out[p]))
    return out

INV=RR=OLD=None
def prepare():
    global INV,RR,OLD
    INV=load();RR={}
    for n,m in INV.items():
        p=m['p'];assert rvec(m['tab'],p+1)==list(map(Q,S[n]['relative']))
        RR[n]=[list(map(Q,S[n]['relative'])),rvec(m['tab'],p+2)]
    OLD=previous_geometry()

def one(s):
    inv,R,old=INV,RR,OLD
    res={};maxcheck=0.
    P=Polynomial(s);tr=read(BASE/'cache'/f'{s.id}-truth.json.gz')
    res[s.id]={}
    for reg,i in [(0,0),(1,8)]:
        t=Q(tr['times'][i]);y=tuple(map(Q,tr['states'][i]));d=s.d
        df,rx,rt,fr=elementary(s,t,y);cols={};geo={}
        aa=series(P,t,y,Q(1),10,256)
        for n in range(1,11):
            L={j:[q/(fac(tree)*sym(tree))for q in df(tree)[:-1]]for j,tree in enumerate(trees(n))if any(df(tree)[:-1])}
            a=weighted_columns(L,[Q(1)]*len(trees(n)),d)
            with G.context(precision=256):
                dev=max(abs(F(r)-z[n])for r,z in zip(a,aa))/max(Q(1),max(abs(F(r))for r in a))
            maxcheck=max(maxcheck,float(dev))
            assert dev<1e-62,(s.id,reg,n,str(dev))
            cols[n]=L
            if n in range(6,10):
                ff=np.zeros((d,len(trees(n))))
                for j,c in L.items():ff[:,j]=list(map(float,c))
                q=ff.T@ff;trace=float(np.trace(q));norm=float(np.linalg.norm(q))
                assert trace>0 and norm>0
                prior=sorted(((float(np.sum(q*r)/norm),name)for name,r in old[n-1]),reverse=True)
                mass=defaultdict(float)
                for j,tree in enumerate(trees(n)):mass[branches(tree)]+=float(q[j,j])/trace
                geo[str(n-1)]=dict(maxPriorCosine=prior[0][0],nearest=prior[0][1],
                   priorCount=len(prior),trace=trace,branchMass=dict(mass),
                   nonzeroColumns=len(L),treeCount=len(trees(n)))
        rec=dict(geometry=geo,rhoX2=float(rx),rhoT2=float(rt),fieldRMS=math.sqrt(float(fr)),methods={})
        for name,m in inv.items():
            p=m['p'];A=weighted_columns(cols[p+1],R[name][0],d)
            B=weighted_columns(cols[p+2],R[name][1],d)
            vals=dict(principal=magnitude(A),next=magnitude(B),mesh={})
            for div in (1,2):
                h=s.h/div
                r0=dict(principal=float(h**(p+1))*magnitude(A),twoGrade=float(h**(p+1))*magnitude(add(A,B,h)),
                        formats={})
                for q in PREC:
                    fmt=S[name]['formats'][str(q)];leak=list(map(Q,fmt['leakage']))
                    v=[Q(0)]*d
                    for a,tree in zip(leak,((),((),),(((),),),((),()))):
                        v=add(v,df(tree)[:-1],a*h**(sum_tree(tree)))
                    pred=magnitude(v)*2.**(-q)
                    A0,b0=rounded(m['tab'],q);Ct=sum(a*a for a,row in zip(b0,A0)if sum(row))
                    st=Q(fmt['C_out2'])+Q(fmt['C_store2'])+Q(fmt['C_stage2'])*rx+Ct*rt
                    ctx=float(h)*2.**(-q)*math.sqrt(float(fr*st/Q(6)))
                    r0['formats'][str(q)]=dict(signedLeakageThroughThree=pred,contextArithmetic=ctx)
                vals['mesh'][str(div)]=r0
            rec['methods'][name]=vals
        res[s.id][str(reg)]=rec
    print(s.id,'exact tree recurrence and Taylor check',maxcheck,
      'new/prior cosines p5/p8',[(res[s.id][str(r)]['geometry']['5']['maxPriorCosine'],
         res[s.id][str(r)]['geometry']['8']['maxPriorCosine'])for r in (0,1)],flush=True)
    ans=dict(maxTaylorCheck=maxcheck,case=res[s.id])
    dump(BASE/'cache'/f'{s.id}-principal.json.gz',ans)
    return ans

def main():
    import argparse,time
    from concurrent.futures import ProcessPoolExecutor,as_completed
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3)
    p.add_argument('--resume',action='store_true');o=p.parse_args()
    t0=time.monotonic();prepare();print('exact two-grade tableau coefficients and prior Gram shapes ready',time.monotonic()-t0,flush=True)
    res={};maxcheck=0.;pending=[]
    for s in cases():
        path=BASE/'cache'/f'{s.id}-principal.json.gz'
        if o.resume and path.exists():
            a=read(path);res[s.id]=a['case'];maxcheck=max(maxcheck,a['maxTaylorCheck'])
        else:pending.append(s)
    if pending:
        with ProcessPoolExecutor(max_workers=o.workers)as pool:
            fs={pool.submit(one,s):s.id for s in pending}
            for fx in as_completed(fs):
                a=fx.result();res[fs[fx]]=a['case'];maxcheck=max(maxcheck,a['maxTaylorCheck'])
                print('checkpoint',fs[fx],time.monotonic()-t0,flush=True)
    res={s.id:res[s.id] for s in cases()}
    dump(BASE/'principal.json.gz',dict(maxTaylorCheck=maxcheck,cases=res))

@cache
def sum_tree(t):return 1+sum(map(sum_tree,t))

if __name__=='__main__':main()
