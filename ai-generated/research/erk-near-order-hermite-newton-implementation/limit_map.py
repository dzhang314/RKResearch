#!/usr/bin/env python3
"""The exact confluent polynomial-algebra limit, with no finite differences."""
from newton_map import *
import importlib.util
spec=importlib.util.spec_from_file_location('newton_benchmark_run',HERE/'run.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
prep_cases,lgerr,evalmap,PREC,ORDERS,med,gzwrite,log2q=(getattr(mod,k)for k in ('prep_cases','lgerr','evalmap','PREC','ORDERS','med','gzwrite','log2q'))
import json,statistics as st
from pathlib import Path

def limit_table(p):
    A,b,_A1,_b1,blocks,pole=base(p)
    ix=[];off=0;tensor=[]
    for bi,n in enumerate(blocks):
        ix.extend((bi,off,j)for j in range(n));off+=n
        tensor.append(tuple(tuple((i,k-i,Q(1))for i in range(k+1))for k in range(n)))
    A0,b0=rowmat(A),rowvec(b)
    return dict(p=p,blocks=blocks,ix=tuple(ix),algebra=(A0,b0,tuple(tensor)))

def check_limit(tab):
    A,b,tensor=tab['algebra'];p=tab['p'];e=[Q(0)]*p
    for bi,off,k in tab['ix']:
        if not k:e[off]=Q(1)
    unit=tuple(e)
    def mul(x,y):
        z=[]
        for bi,off,k in tab['ix']:
            z.append(sum((x[off+i]*y[off+j]*c for i,j,c in tensor[bi][k]),Q(0)))
        return tuple(z)
    @lru_cache(None)
    def av(t):
        v=phi(t);return tuple(sum((a*v[j]for j,a in row),Q(0))for row in A)
    @lru_cache(None)
    def phi(t):
        v=unit
        for ch in t:v=mul(v,av(ch))
        return v
    for n in range(1,p+1):
        for t in trees(n):
            v=phi(t);assert sum(a*v[j]for j,a in b)==Q(1,fac(t)),(p,t)
    return sum(len(trees(j))for j in range(1,p+1))

def main():
    models,cases=prep_cases();R=[];meta=[]
    for p in ORDERS:
        tab=limit_table(p);num=check_limit(tab)if p<=12 else None
        finite=table(p,48);base=table(p,4)
        print('limit',p,'exact tree weights',num,flush=True)
        for c in cases:
            P,y,dt=c['P'],c['y'],c['dt'];d=c['d'];den=c['den']
            z,sz=evalmap(tab['algebra'],'algebra',tab['ix'],P,y,dt,512);assert sz=='ok'
            zz,st2=evalmap(tab['algebra'],'algebra',tab['ix'],P,y,dt,640);assert st2=='ok'
            e=lgerr(z,zz,den);assert e is None or e<-350
            z=z[:d];f,sf=evalmap(finite['algebra'],'algebra',finite['ix'],P,y,dt,512);assert sf=='ok'
            tr=lgerr(z,c['flow'],den);fi=lgerr(f[:d],z,den)
            for q0 in PREC:
                stored=roundrep(tab['algebra'],'algebra',q0)
                s,ss=evalmap(stored,'algebra',tab['ix'],P,y,dt,640);assert ss=='ok'
                actual,sa=evalmap(stored,'algebra',tab['ix'],P,y,dt,q0);assert sa=='ok'
                s=s[:d];actual=actual[:d]
                total=lgerr(actual,c['flow'],den)
                R.append(dict(p=p,q=q0,model=c['mi'],state=c['qi'],step=c['si'],
                   idealTrunc=tr,idealResolved=tr is not None and tr>c['ref_log2radius']+4,
                   finite48Difference=fi,implemented=lgerr(actual,z,den),
                   storage=lgerr(s,z,den),arithmetic=lgerr(actual,s,den),
                   total=total,totalResolved=total is not None and total>c['ref_log2radius']+4,
                   ops=opcount(tab,'algebra',P),rawOps=opcount(base,'raw',P),
                   referenceRadius=c['ref_log2radius']))
        meta.append(dict(p=p,exactLimitTreeCount=num))
    gzwrite(HERE/'limit-cells.json.gz',R)
    (HERE/'limit-checks.json').write_text(json.dumps(meta,indent=1,sort_keys=True)+'\n')
    out=[]
    for p in ORDERS:
      for q0 in PREC:
       A=[r for r in R if r['p']==p and r['q']==q0]
       out.append(dict(p=p,q=q0,rows=len(A),idealResolved=sum(r['idealResolved']for r in A),
          totalResolved=sum(r['totalResolved']for r in A),idealMedian=med(r['idealTrunc']for r in A if r['idealResolved']),
          finite48DifferenceMedian=med(r['finite48Difference']for r in A),
          totalMedian=med(r['total']for r in A if r['totalResolved']),
          implementedMedian=med(r['implemented']for r in A),storageMedian=med(r['storage']for r in A),
          arithmeticMedian=med(r['arithmetic']for r in A),
          opRatioMedian=med(r['ops']/r['rawOps']for r in A)))
    (HERE/'limit-summary.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    for r in out:
     if r['q']in(53,113):print(r)
if __name__=='__main__':main()
