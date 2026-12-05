#!/usr/bin/env python3
"""Exact principal relative-error geometry for polynomial problems.
The benchmark supplies independently implemented ODEs. No trajectories run.
Covariance similarities/effective ranks are numerical; derivative contractions
and principal errors are rational. Use component-unit scales from case definitions."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import math,sys,json
import numpy as np
import gmpy2 as G
from hierarchy import Q,trees,fac,sym,size,branch,weights
def polynomial_rows(sp,P):
    d=sp['dim'];kind=sp['model'];rows=P.qdef(sp)
    if rows is not None:return rows
    rows=[[] for _ in range(d)]
    def at(i,c,*j):rows[i].append((Q(c),j))
    if kind=='top':
        at(0,1,1,2);at(1,-1,0,2);at(2,-Q(sp['m']),0,1)
    elif kind=='kaps':
        a=sp['rate'];at(0,-2-a,0);at(0,a,1,1);at(1,1,0);at(1,-1,1);at(1,-1,1,1)
    elif kind=='cascade':
        at(0,-2,0)
        for i in range(1,d-1):at(i,2,i-1);at(i,-2,i)
        at(d-1,2,d-2)
    else:return None
    return rows
def jet_rows(rows,x):
    d=len(x);zero=(Q(0),)*d
    # Evaluate f, Df, and the constant D²f exactly. Repeated indices matter.
    f=tuple(sum(c*math.prod(x[j] for j in mon) for c,mon in row) for row in rows)
    J=[];H=[]
    for row in rows:
        j=defaultdict(lambda:Q(0));k=[]
        for c,mon in row:
            if len(mon)==1:j[mon[0]]+=c
            if len(mon)==2:
                a,b=mon;j[a]+=c*x[b];j[b]+=c*x[a];k.append((c,a,b))
        J.append(tuple((i,v) for i,v in j.items() if v));H.append(tuple(k))
    @lru_cache(None)
    def diff(t):
        if len(t)==0:return f
        if len(t)==1:
            a=diff(t[0]);return tuple(sum(v*a[i] for i,v in row) for row in J)
        if len(t)==2:
            a,b=map(diff,t);return tuple(sum(c*(a[i]*b[j]+a[j]*b[i]) for c,i,j in row) for row in H)
        return zero
    return diff
def principal_matrices(base):
    sys.path.insert(0,str(base));import tables as T;import problems as P
    inv=T.load();data={};eps={}
    for name,d in inv.items():
        p=d['p'];W=weights(d['tab']);eps[name]=[W(t)*fac(t)-1 for t in trees(p+1)]
    for p in range(5,9):
        data[str(p)]={'cases':{},'cosines':[]};pool={}
        ts=trees(p+1);r={m:v for m,v in eps.items() if inv[m]['p']==p}
        for sp in P.specs:
            rows=polynomial_rows(sp,P)
            if rows is None:continue
            x=tuple(Q(s) for s in sp['y0']);sc=tuple(Q(s) for s in sp.get('scale',[1]*len(x)))
            V=jet_rows(rows,x);M=[]
            for t in ts:
                n=fac(t)*sym(t);M.append(tuple(a/n/b for a,b in zip(V(t),sc)))
            # Validate f(y) against the separate benchmark RHS.
            with G.context(precision=192):
                check=P.rhs(sp)(G.mpfr(0),tuple(map(G.mpfr,x)))
                assert max(abs(G.mpfr(a)-b) for a,b in zip(V(()),check))<max(1,max(map(abs,check)))*G.mpfr(2)**-180
            vis=defaultdict(lambda:Q(0));tr=Q(0)
            for t,row in zip(ts,M):
                ss=sum(a*a for a in row);vis[branch(t)]+=ss;tr+=ss
            if not tr:
                print('all derivatives zero:',sp['key'],p);continue
            weighted=np.array([[float(a) for a in v] for v in M]).T
            weighted/=np.linalg.norm(weighted)
            gram=np.dot(weighted.T,weighted);frob=float(np.linalg.norm(gram));er=1/(frob*frob)
            key=sp['key'];pool[key]=gram/frob
            errs={}
            for m,v in r.items():
                e=[sum(a*b for a,b in zip(v,zz)) for zz in zip(*M)]
                # Same per-coordinate RMS convention as trajectory.py.
                ee=sum(z*z for z in e)/len(x);errs[m]=float(ee)
            data[str(p)]['cases'][key]={'dimension':len(x),'trace':float(tr),'relativeBranchMass':{str(j):float(v/tr) for j,v in vis.items()},'effectiveRank':er,'principalErrorSquaredPerCoord':errs}
        keys=list(pool)
        for i,k in enumerate(keys):
            for l in keys[i+1:]:
                data[str(p)]['cosines'].append([k,l,min(1,float(np.sum(pool[k]*pool[l])))])
        print('p',p,'cases',len(pool))
        if p==5:
            print('problem: branch mass (0,1,2), effective rank')
            for k,v in data[str(p)]['cases'].items():
                print(k, [round(v['relativeBranchMass'].get(str(j),0),5) for j in range(3)],round(v['effectiveRank'],4))
            for k,l,c in data[str(p)]['cosines']:
                if c>.95 or c<.05:print('cosine',round(c,5),k,l)
    return data
if __name__=='__main__':
    ds=principal_matrices(Path(sys.argv[1]).resolve());Path('jet-fingerprints.json').write_text(json.dumps(ds,sort_keys=True,indent=1)+'\n')
