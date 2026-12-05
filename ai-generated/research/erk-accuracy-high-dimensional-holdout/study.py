#!/usr/bin/env python3
"""Frozen direct-Butcher experiments on five distinct spatial mechanisms."""
from pathlib import Path
import os,sys,json,gzip,math
import gmpy2 as G
from models import Q,load as cases,BASE
from reference import Polynomial,read,dump,rms
BR=Path(os.getenv('RK_BENCHMARK',BASE.parents[1]/'rk-accuracy-benchmark-lane'))
sys.path.insert(0,str(BR))
from tables import load,trees,fac,sym
from functools import cache
import numpy as np
PREC=(11,24,53);HIGH=256
COLLOCAL='case method regime divisor bits trunc coeff initial arith total floor'.split()
COLGLOBAL='case method divisor bits horizon steps trunc coeff initial arith total floor'.split()

def rounded(tab,q):
    with G.context(precision=q):
        return tuple(tuple(Q(G.mpfr(a))for a in row)for row in tab[0]),tuple(Q(G.mpfr(a))for a in tab[1])
def cast_table(tab,bits):
    with G.context(precision=bits):
        F=G.mpfr;z=F(0)
        A=tuple(tuple((j,F(a))for j,a in enumerate(row)if a)for row in tab[0])
        b=tuple((j,F(v))for j,v in enumerate(tab[1])if v)
        A=A[:1+max(j for j,v in b)];c=tuple(sum((v for j,v in row),z)for row in A)
        return A,b,c

def stage_positive(s,y):
    if 'thermoelastic' in s.id:return min(y[2*s.params['N']:])>0
    if 'fractional' in s.id:return min(y)>0
    if 'broadwell' in s.id or 'fokker-planck' in s.id:return min(y)>=0
    return True

def calculate(P,tab,bits,y,t,h,N,add):
    """Same stored order, no FMA, clock sum in active arithmetic; full polynomial RHS."""
    field=P.field(bits);A,b,c=cast_table(tab,bits);s=P.s
    with G.context(precision=bits):
        F=G.mpfr;z=F(0);h=F(h);t=F(t);x=tuple(F(v)for v in y);d=len(x)
        record=[];nonphysical=0;bad=None
        for n in range(N):
            K=[];tn=t+n*h
            def comb(row):
                v=[z]*d
                for j,a in row:v=[q+a*w for q,w in zip(v,K[j])]
                return tuple(h*q for q in v)
            for i,row in enumerate(A):
                Y=tuple(v+w for v,w in zip(x,comb(row)))if row else x
                if not stage_positive(s,Y):nonphysical+=1
                # Polynomial is defined beyond the positive branch, but such a run
                # does not qualify as a physical fractional porous-medium experiment.
                k=field(tn+h*c[i] if s.time else tn,Y)
                K.append(k)
            dx=comb(b)
            x=tuple(v+w for v,w in zip(x,dx))if add else dx
            if any(not G.is_finite(v)or abs(v)>2**32 for v in x):
                bad=n+1;break
            if add:
                if not stage_positive(s,x):nonphysical+=1
            record.append(x)
        return record,nonphysical,bad

def step(P,tab,bits,y,t,h):
    a,nonphysical,bad=calculate(P,tab,bits,y,t,h,1,False)
    if bad:raise ArithmeticError(('local nonfinite',P.s.id,bad))
    return a[0],nonphysical

def calc_scores(inv):
    S={}
    for name,m in inv.items():
        A,b=m['tab'];p=m['p'];s=len(b)
        @cache
        def phi(t):
            if not t:return tuple(Q(1)for _ in b)
            z=[apply(c)for c in t]
            return tuple(math.prod(x)for x in zip(*z))
        @cache
        def apply(t):
            z=phi(t);return tuple(sum(a*z[j]for j,a in enumerate(row))for row in A)
        for grade in range(1,p+1):
            for tree in trees(grade):
                assert fac(tree)*sum(a*v for a,v in zip(b,phi(tree)))==1,(name,grade,tree)
        n=p+1;tt=trees(n);rr=[fac(t)*sum(a*v for a,v in zip(b,phi(t)))-1 for t in tt]
        assert any(rr),(name,'exact classical order')
        ee=[r/(fac(t)*sym(t))for r,t in zip(rr,tt)]
        chain=next(i for i,t in enumerate(tt)if fac(t)==math.factorial(n))
        rec=dict(order=p,stages=s,group=m['group'],family=m['family'],
          relative=list(map(str,rr)),conventional=list(map(str,ee)),
          relativeMax=float(max(map(abs,rr))),relativeL2=math.sqrt(float(sum(r*r for r in rr))),
          conventionalL2=math.sqrt(float(sum(e*e for e in ee))),conventionalMax=float(max(map(abs,ee))),
          chain=float(abs(rr[chain])),sumB=float(sum(map(abs,b))))
        rec['linearOrder']=p;z=tuple(Q(1)for _ in b)
        for k in range(1,s+2):
            a=sum(x*y for x,y in zip(b,z))
            if a*math.factorial(k)!=1:
                rec['linearOrder']=k-1;rec['firstChain']=str(a*math.factorial(k)-1);break
            z=tuple(sum(a*z[j]for j,a in enumerate(row))for row in A)
        rec['formats']={}
        for q in PREC:
            Ar,br=rounded(m['tab'],q);cr=tuple(sum(row)for row in Ar);u=Q(1,2**q)
            chain3=sum(br[i]*sum(a*cr[j]for j,a in enumerate(row))for i,row in enumerate(Ar))
            leak=[(sum(br)-1)/u,(sum(a*v for a,v in zip(br,cr))-Q(1,2))/u,
                  (chain3-Q(1,6))/u,(sum(a*v*v for a,v in zip(br,cr))-Q(1,3))/(2*u)]
            k=1 if leak[0] else 2 if leak[1] else 3
            mag=abs(leak[k-1])if k<3 else max(map(abs,leak[2:]))
            pow2=lambda a:a and (abs(a.numerator)&(abs(a.numerator)-1))==0 and (a.denominator&(a.denominator-1))==0
            B=Q(0);C=Q(0);nz=0
            for a in br:
                if not a:continue
                if not pow2(a):C+=a*a
                B+=a
                if nz:C+=B*B
                nz+=1
            D=sum(a*a for a,row in zip(br,Ar)if any(row));E=sum(a*a for a in br)
            rec['formats'][str(q)]=dict(grade=k,magnitude=str(mag),leakage=list(map(str,leak)),
                    C_out2=str(C),C_stage2=str(D),C_store2=str(E),K0=math.sqrt(float(C+D+E)))
        S[name]=rec
    return S

def local_one(s):
    P=Polynomial(s);tr=read(BASE/'cache'/f'{s.id}-truth.json.gz');rows=[];phys=[];fails=[];maxcheck=0.
    inv=load()
    with G.context(precision=HIGH):
        for key,v in tr['local'].items():
            reg,div=map(int,key.split('/'));h=s.h/div;t=Q(v['time'])
            y=tuple(map(Q,v['initial']));truth=tuple(map(Q,v['endpoint']))
            inc=tuple(G.mpfr(a)-G.mpfr(z)for a,z in zip(truth,y))
            for name,m in inv.items():
                tab=m['tab']
                try:hi,bad=step(P,tab,HIGH,y,t,h)
                except ArithmeticError as e:fails.append([name,reg,div,'high',repr(e)]);continue
                if bad:phys.append([name,reg,div,'high',bad])
                if reg==0 and div==1:
                    check,_=step(P,tab,208,y,t,h);maxcheck=max(maxcheck,float(rms(hi,check)))
                et=float(rms(hi,inc));floor=int(et<=64*(v['certifiedRadius']+1e-64))
                for q in PREC:
                    yq=tuple(G.mpfr(a)for a in y)
                    with G.context(precision=q):yq=tuple(G.mpfr(a)for a in y)
                    ar=rounded(tab,q)
                    try:
                        cf,bc=step(P,ar,HIGH,y,t,h)
                        init,bi=step(P,ar,HIGH,yq,t,h) if any(Q(a)!=b for a,b in zip(yq,y))else(cf,bc)
                        lo,bl=step(P,ar,q,yq,t,h)
                        err=[et,float(rms(cf,hi)),float(rms(init,cf)),float(rms(lo,init)),float(rms(lo,inc))]
                        if all(map(math.isfinite,err)):rows.append([s.id,name,reg,div,q,*err,floor])
                        else:fails.append([name,reg,div,q,'nonfinite magnitude'])
                        if bc or bi or bl:phys.append([name,reg,div,q,bc,bi,bl])
                    except ArithmeticError as e:fails.append([name,reg,div,q,repr(e)])
    assert maxcheck<1e-54,(s.id,'MPFR replay',maxcheck)
    return dict(columns=COLLOCAL,rows=rows,physicalViolations=phys,failures=fails,maxHighPrecisionRefinement=maxcheck)

def global_one(s):
    P=Polynomial(s);tr=read(BASE/'cache'/f'{s.id}-truth.json.gz');Y=[tuple(map(Q,r))for r in tr['states']]
    rows=[];phys=[];fails=[];maxcheck=0.;inv=load()
    inv={name:m for name,m in inv.items()if m['group']=='published'}
    checked=set();x=tuple(s.x0)
    with G.context(precision=HIGH):
        for name,m in inv.items():
            tab=m['tab']
            for div in (1,2):
                N=8*div;h=s.h/div;idx=lambda k:k*(2//div)
                hi,bh,fh=calculate(P,tab,HIGH,x,Q(0),h,N,True)
                if m['p'] not in checked and div==2 and fh is None:
                    check,bc,fc=calculate(P,tab,208,x,Q(0),h,N,True)
                    if fc is None:maxcheck=max(maxcheck,float(rms(hi[-1],check[-1])))
                    checked.add(m['p'])
                for q in PREC:
                    with G.context(precision=q):xq=tuple(G.mpfr(a)for a in x)
                    ar=rounded(tab,q)
                    cf,bc,fc=calculate(P,ar,HIGH,x,Q(0),h,N,True)
                    it,bi,fi=calculate(P,ar,HIGH,xq,Q(0),h,N,True)if any(Q(a)!=b for a,b in zip(xq,x))else(cf,bc,fc)
                    lo,bl,fl=calculate(P,ar,q,xq,Q(0),h,N,True)
                    if bh or bc or bi or bl:phys.append([name,div,q,bh,bc,bi,bl])
                    for mult in (2,8):
                        k=mult*div;i=idx(k);bad=[(tag,f)for tag,f in [('high',fh),('coef',fc),('initial',fi),('arithmetic',fl)]if f and f<=k]
                        if bad:fails.append([name,div,q,mult,bad]);continue
                        a,b,c,d,e=Y[i],hi[k-1],cf[k-1],it[k-1],lo[k-1]
                        et=float(rms(b,a));err=[et,float(rms(c,b)),float(rms(d,c)),float(rms(e,d)),float(rms(e,a))]
                        floor=int(et<=64*(tr['radii'][i]+1e-64))
                        if all(map(math.isfinite,err)):rows.append([s.id,name,div,q,mult,k,*err,floor])
                        else:fails.append([name,div,q,mult,'nonfinite magnitude'])
    assert maxcheck<1e-53,(s.id,'trajectory MPFR replay',maxcheck)
    return dict(columns=COLGLOBAL,rows=rows,physicalViolations=phys,failures=fails,maxHighPrecisionRefinement=maxcheck)

if __name__=='__main__':
    import argparse
    from concurrent.futures import ProcessPoolExecutor
    p=argparse.ArgumentParser();p.add_argument('what',choices=['freeze','local','global','gather']);p.add_argument('--workers',type=int,default=2);p.add_argument('--ids',nargs='*');op=p.parse_args()
    if op.what=='freeze':
        path=BASE/'scores-frozen.json'
        ss=calc_scores(load());path.write_text(json.dumps(ss,sort_keys=True,indent=1)+'\n')
        print(len(ss),'exact tableaux and q-specific score definitions frozen')
    elif op.what in ('local','global'):
        assert (BASE/'scores-frozen.json').is_file(),'freeze the scores before observing errors'
        S=[s for s in cases()if not op.ids or s.id in op.ids]
        f=local_one if op.what=='local' else global_one
        with ProcessPoolExecutor(max_workers=op.workers)as po:
            fs=[po.submit(f,s)for s in S]
            for s,fx in zip(S,fs):
                r=fx.result();dump(BASE/'cache'/f'{s.id}-{op.what}.json.gz',r)
                print(s.id,op.what,len(r['rows']),'failures',len(r['failures']),'stage violations',len(r['physicalViolations']),'HPcheck',r['maxHighPrecisionRefinement'],flush=True)
    else:
        S=cases();T={}
        for op in ('local','global'):
            rs=[read(BASE/'cache'/f'{s.id}-{op}.json.gz')for s in S]
            dump(BASE/f'{op}-observations.json.gz',dict(columns=rs[0]['columns'],
              rows=[r for z in rs for r in z['rows']],records={s.id:{k:v for k,v in z.items()if k not in ('rows','columns')}for s,z in zip(S,rs)}))
        for s in S:
            d=read(BASE/'cache'/f'{s.id}-truth.json.gz')
            T[s.id]={k:v for k,v in d.items()if k not in ('states','local')}
            T[s.id]['local']={k:{q:v for q,v in r.items()if q not in ('initial','endpoint')}for k,r in d['local'].items()}
        (BASE/'reference-checks.json').write_text(json.dumps(T,sort_keys=True,indent=1)+'\n')
