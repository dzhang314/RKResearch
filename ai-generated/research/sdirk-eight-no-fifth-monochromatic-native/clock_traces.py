"""Trace the 36 source-field five-mark exclusions, retaining only local scalar steps."""
from pathlib import Path
import importlib.util,sys,json
from fractions import Fraction
from collections import Counter
import os
R=Path(os.environ['RK_GENERATOR_REPO'])/'ai-generated/research/sdirk-eight-depth-seven-two-distinct-interior-doubletons'
def get(n,p):s=importlib.util.spec_from_file_location(n,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
mod=get('rtlab',R/'certify.py');G=mod.p;zr=mod.zero;Q=mod.Q
src=json.loads((R/'rank-traces.json').read_text())
clean=mod.clean
norm=lambda z:tuple(map(str,(z%G)))
coords={};rules={};words=set()
def track(S,M,t,ass):
 code,(cut,L,R),*extra=t;coordsig=tuple(M[i] for i in L+R);w=(''.join(M[i] for i in L),''.join(M[i] for i in R));words.add(w)
 orig=clean({m:Q(a) for m,a in mod.wm.covariance(list(map(int,M)),L,R).items()})
 for j,z in ass.items():orig=mod.sub(orig,j,z)
 live=mod.vars(orig);ctx=tuple(('*' if i not in ass else norm(ass[i])) for i in L+R)
 branches=[]
 if code=='reject':assert not live and orig[0]!=0
 elif code=='linear':
  j,tail=extra;assert live==[j];x=(-orig.get(0,zr)*mod.inv(orig[1<<j]))%G;coords[norm(x)]=x
  branches=[(int(M[j]),norm(x),track(S,M,tail,{**ass,j:x}))]
 elif code=='split':
  i,j,t0,t1=extra;assert live==[i,j];den=orig[(1<<i)+(1<<j)];inv=mod.inv(den);x=(-orig.get(1<<j,zr)*inv)%G;y=(-orig.get(1<<i,zr)*inv)%G
  assert (orig.get(0,zr)-den*x*y)%G==0
  coords[norm(x)]=x;coords[norm(y)]=y
  branches=[(int(M[i]),norm(x),track(S,M,t0,{**ass,i:x})),(int(M[j]),norm(y),track(S,M,t1,{**ass,j:y}))]
 ident=(w,ctx)
 result=(code,tuple((u,c)for u,c,_ in branches))
 assert ident not in rules or rules[ident]==result
 rules[ident]=result
 return ident,branches
trees={k:track(*k.split(':'),v['tree'],{}) for k,v in src.items() if len(k.split(':')[1])==5}
if __name__=='__main__':
 print('layouts',len(trees),'clock words',len(words),'distinct local rules',len(rules),'',Counter(c for c,_ in rules.values()),'unique algebraic clock reads',len(coords))
 ds=Counter();bits=Counter()
 for t,r in coords.items():
  ds[r.degree()]+=1;bits[max(int(r.denom()).bit_length(),max((int(Fraction(v).numerator).bit_length()for v in t),default=0))//64]+=1
 print('clock representative degrees',ds,'bits buckets of 64',bits)
 for t in list(coords)[:8]:print(t)
