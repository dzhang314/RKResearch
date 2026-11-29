#!/usr/bin/env python3
"""Exactly one outside (13-primary) proper gap: reconstruct paid scalar weights and low reverse gates."""
from pathlib import Path
import runpy,json,sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from functools import cache
from math import gcd
base=runpy.run_path(str(Path(__file__).resolve().parent.parent/'dirk12-twelve-scalar-unit-gap-obstruction'/'check.py'))
globals().update({n:base[n] for n in ('outside','ratios','graphs','scalar_numerators','weights','fit_G','row_data','linear','second_phases','live_trials')})

def rho(x,p=13):
    return sum(pow(x,k,p)*pow(k,-1,p) for k in range(1,p))%p

def enum_form():
 nodes=ratios();edge,cliques=graphs(nodes)
 masks=[1<<(x.numerator*pow(x.denominator,-1,13)%13) for x in nodes]
 all13=(1<<13)-1
 good={all13^((1<<a)|(1<<b)) for a,b in combinations(range(2,13),2) if rho(a)==rho(b)}
 assert len(good)==5
 @cache
 def extract(n):
  v=outside(n)
  if v<=1:return 0
  m=v
  while m%13==0:m//=13
  return v if m==1 else 0
 C=Counter();live=[];silent=[];possible=[]
 for j,x in enumerate(nodes):
  for i in range(j):
   if masks[j]!=masks[i]:continue
   y=nodes[i];T=extract(x.numerator*y.denominator-x.denominator*y.numerator)
   if not T:continue
   E=edge[i]&edge[j]
   if E.bit_count()<8:continue
   C['gap pairs in broad search']+=1
   m0=3|masks[i]
   for ids in cliques(E,8):
    C['meshes']+=1
    C['gap '+str(T)]+=1
    mask=m0
    for k in ids:mask|=masks[k]
    if mask not in good:continue
    C['pass harmonic 13']+=1
    X=(Q(0),Q(1),y,x,*(nodes[k] for k in ids));H=scalar_numerators(X)
    if H[2]%T or H[3]%T:continue
    C['paid weights']+=1
    if not H[1]:C['zero terminal']+=1;continue
    # At the two gap ends Q_i(x_i) = 13^e * an S-unit. At all others it is an S-unit.
    # w_1 | w_i iff H_1 | H_i/13^e up to S-unit associates, *not* simply H_1 | H_i.
    Hpay=[a//T if k in (2,3) else a for k,a in enumerate(H)]
    J=tuple(k for k in range(2,12) if H[k] and Hpay[k]%outside(Hpay[1])==0)
    if not J:continue
    C['paid first live meshes']+=1
    Z=tuple(k for k in range(2,12) if not H[k])
    if Z:
     silent.append((X,J,Z))
    else:
     live_trials(X,H,J,C,live) # uses the honest H_i for the w_i/g_i ratios.
 print('initial exact search',sorted(C.items()),'live triples',len(live),'silent candidates',len(silent),flush=True)
 return C,live,silent

def early(G,X,w,r):
 s=linear(*row_data((1,*r),X,w,G))
 return s is not None and all(outside(v.denominator)==1 for v in s[1].values())

def partials(c,l,s):
 alive=[];zkeep=[]
 for X,I,h,q in l:
  w=weights(X);G=fit_G(X,w,*I[:2],h);assert G[I[-1]]==w[I[-1]]*q
  if all(early(G,X,w,I[:k]) for k in range(1,4)):
   alive.append((X,I,h,q))
 for X,J,Z in s:
  w=weights(X);V=set(range(2,12));assert Z==tuple(k for k in range(2,12) if not w[k])
  for i in J:
   for j in (V-set(Z))-{i}:
    for h in second_phases(X[i],X[j]):
     if h==(1-X[j])**3/6 and j not in J:continue
     G=fit_G(X,w,i,j,h)
     def rec(T,n):
      if len(T)>=3:
       zkeep.append((X,i,j,h,T));return
      S=V-set(T)
      if n<2:S&={*Z,(i,j)[n]}
      for k in sorted(S):
       U=(*T,k)
       if early(G,X,w,U):rec(U,n+(k not in Z))
     rec((),0)
 print('direct paid unique taps through row 3',len(alive),'silent prefixes',len(zkeep),'rational low live trials',len(l),flush=True)
 data={'counts':dict(c),'live':[[list(map(str,X)),I,str(h),str(q)] for X,I,h,q in l],
       'live-surv':[[list(map(str,X)),I,str(h),str(q)] for X,I,h,q in alive],
       'silent':[[list(map(str,X)),J,Z] for X,J,Z in s],
       'silent-surv':[[list(map(str,X)),i,j,str(h),T] for X,i,j,h,T in zkeep]}
 return data
def fourth_gates(D):
    def red(q,p): return q.numerator*pow(q.denominator,-1,p)%p
    out=[]
    for xx,i,j,h,T in D['silent-surv']+[[x,t[0],t[1],h,t]for x,t,h,q in D['live-surv']]:
        X=tuple(map(Q,xx));w=weights(X);G=fit_G(X,w,i,j,Q(h))
        Z={k for k in range(2,12) if not w[k]}
        p=67 if Z else 373
        assert all(red(w[k],p)==0 for k in T)
        V=sorted(set(range(2,12))-set(T),key=lambda k:X[k])
        res=[red(6*G[k]-w[k]*(1-X[k])**3,p) for k in V]
        expected = [60,14,18,62,61,53,26] if Z else [244,1,277,124,340,204,156]
        assert res==expected and all(res)
        assert not any(x*3/2 in X[2:] and x*2 in X[2:] for x in X[2:])
        # Independent check at the rational inputs: all five equations are
        # consistent at row four, but force at least one unpaid coordinate.
        for k in V:
            r=linear(*row_data((1,*T,k),X,w,G))
            assert r is not None and len(r[1])==5
            assert any(v.denominator%p==0 for v in r[1].values())
        print('terminal and proper prefix:',[str(X[k]) for k in [1,*T]],'fourth residues',
              p,list(zip([str(X[k]) for k in V],res)))
        out.append((p,res))
    assert len(out)==4

if __name__=='__main__':
    D=partials(*enum_form())
    counts=D['counts']
    assert all(counts[k]==v for k,v in {
        'gap pairs in broad search':18621,'meshes':12157200,'pass harmonic 13':1105200,
        'paid weights':1105200,'paid first live meshes':212,'zero terminal':1,
        'live pairs':5664,'live triples':45312}.items())
    assert [len(D[k]) for k in ('live','live-surv','silent','silent-surv')]==[4,2,22,2]
    fourth_gates(D)
    print('All one-13-primary-gap prefixes closed; no top pairing assumed.')
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(D,separators=(',',':'))+'\n')
