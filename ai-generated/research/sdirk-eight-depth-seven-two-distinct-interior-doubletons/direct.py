"""Replay small proof trees via literal tree factorials, binary interpolation and direct substitutions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
from itertools import combinations,product
from flint import fmpq_poly as Q
import json
P=Path(__file__).resolve().parent;B=P.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals';raw=SourceFileLoader('raw_factorial',str(B/'direct.py')).load_module().raw
D=json.loads((B/'candidates.json').read_text());p=Q(D['factors']['d9']);zero=Q([]);one=Q([1]);L=Q(raw('AAAAAAA'))%p
@lru_cache(None)
def subsets(S):return tuple(c for r in range(len(S)+1) for c in combinations(S,r))
@lru_cache(None)
def mom(slots):
 out=[]
 for f in subsets(slots):
  w=''.join('I' if i in f else 'C' if i in slots else 'A' for i in range(7));out.append((f,(-1)**len(f)*Q(raw(w))))
 return out
def value(marks):
 slots=tuple(sorted(marks));v=zero
 for mon,w in mom(slots):
  a=w
  for i in mon:a=a*marks[i]%p
  v+=a
 return v%p
def inverse(q):
 d,u,v=p.xgcd(q);assert d==one and (v*q)%p==one;return v
def checkcase(k,entry):
 S,M=[tuple(map(int,t)) for t in k.split(':')];n=len(M);outputs=[];calls=0
 def F(src,x):
  cut,l,r=src;assert cut in S and l and r and all(M[i]<cut for i in l) and all(M[j]>cut for j in r)
  A={M[i]:x[i] for i in l};B={M[i]-1:x[i] for i in r};assert set(A).isdisjoint(B)
  return (L*value(A|B)-value(A)*value(B))%p
 def reduced(src,assigned):
  sup=tuple(sorted((set(src[1])|set(src[2]))-set(assigned)));allc=subsets(sup);out={}
  for mon in allc:
   x=dict(assigned);x.update({i:one if i in mon else zero for i in sup})
   q=F(src,x)-sum((w for c,w in out.items() if set(c).issubset(mon)),zero);q=q%p
   if not q.is_zero():out[mon]=q
  return out
 def rec(code,x):
  nonlocal calls;calls+=1;t=code[0]
  if t=='pass':
   assert len(x)==n and code[1]==[]
   for k0 in S:
    for l in subsets(tuple(i for i in range(n) if M[i]<k0)):
     for r in subsets(tuple(i for i in range(n) if M[i]>k0)):
      if l and r:assert F((k0,l,r),x).is_zero()
   vals=[[str(c) for c in x[j]] for j in range(n)];assert vals not in outputs;outputs.append(vals);return
  eq=reduced(code[1],x);c=eq.get((),zero)
  if t=='reject':assert set(eq)=={()} and not c.is_zero();return
  if t=='linear':
   j=code[2];u=eq[(j,)];assert set(eq).issubset({(),(j,)})
   rec(code[3],{**x,j:(-c*inverse(u))%p});return
  assert t=='split';i,j=code[2],code[3];u=eq.get((i,),zero);v=eq.get((j,),zero);w=eq[tuple(sorted((i,j)))];assert set(eq).issubset({(),(i,),(j,),tuple(sorted((i,j)))}) and ((w*c-u*v)%p).is_zero()
  rec(code[4],{**x,i:(-v*inverse(w))%p});rec(code[5],{**x,j:(-u*inverse(w))%p})
 rec(entry['tree'],{});assert outputs==entry['survivingClockTuples']
 return calls,len(outputs)
if __name__=='__main__':
 table=json.loads((P/'rank-traces.json').read_text());inc=sum(1 for k in table if len(k.split(':')[1])==5);assert inc==36 and len(table)==51
 nall=0;sol=0
 for k,entry in sorted(table.items()):
  nodes,l=checkcase(k,entry);nall+=nodes;sol+=l
  S,M=[tuple(map(int,t)) for t in k.split(':')];gu=[]
  for a,b,c,d in combinations(M,4):
   if set(S).intersection(range(a+1,c)) and set(S).intersection(range(b+1,d)):gu.append(''.join(map(str,(a,b,c,d))))
  assert gu==entry['eligibleQuartets'];keys=set.intersection(*(set(D['rawResultantFactorization'][u]) for u in gu));assert len(M)==4 or keys=={'g','L','d9'}
 print('independent literal factorial, coefficient interpolation, and exact number-field branch nodes:',nall)
 print('all',inc,'five-mark geometries impossible; verified',sol,'distinct within-profile residual four-clock tuples across 15 layouts')
