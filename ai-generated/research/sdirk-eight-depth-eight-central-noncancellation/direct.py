"""Independently replay the three distinct geometric reductions by literal rooted factorials and integer specialization."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
from math import factorial
from flint import fmpz_poly as Z,fmpq_poly as Q
import json,hashlib
R=Path(__file__).resolve().parent
T=SourceFileLoader('literalPair',str(R.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/direct.py')).load_module()
B=SourceFileLoader('literalCubic',str(R.parent/'sdirk-eight-depth-eight-double-first-nonzero-second/direct.py')).load_module()
X=Z([0,1])
def primitive(f):return (f if f.leading_coefficient()>0 else -f)//f.content()
def sha(p):return hashlib.sha256((';'.join(map(str,primitive(p)))+';').encode()).hexdigest()
@lru_cache(None)
def read(g,w):return B.rawread(g,w)
def gross(g,u,w):return sum(v*read(g,q+w)for q,v in B.tail(g,u,False))
def mixed(g,u,v,w):return sum(a*b*read(g,s+w+t)for s,a in B.tail(g,u,False)for t,b in B.tail(g,v,True))
def lost(g):
 def w(**mk):return gross(g,X,''.join(mk.get(str(i),'N')for i in range(5)))
 L=w();d=w(**{'1':'I'});out=[]
 for i,j in [(1,2),(2,3)]:
  t=lambda a,b:w(**{str(i):a,str(j):b});a=t('C','N');b=t('N','C')
  f=d*d*t('C','C')-a*d*t('I','C')-b*d*t('C','I')+a*b*t('I','I')
  assert (L.degree(),f.degree())==(3,9);out.append(L.resultant(f))
 return out
def cancel(g):
 L=gross(g,X,'NNNNN');assert L.degree()==3;out=[]
 for word,du in [('NNN',6),('INN',9)]:
  vals=[]
  for u in range(2,12):
   M=mixed(g,u,X,word);assert M.degree()==3;vals.append(M.resultant(L))
  inn=B.interpolate(vals);assert inn.degree()==du
  out.append(L.resultant(inn))
 return out
def vert(g,v):
 W=lambda s:mixed(g,X,v,s);L=W('NNN');d=W('INN');ax=W('CNN')
 F=B.cut(g,B.tail(g,X,False),5);tri=F(((0,ax,d),),((2,1-g*(1+2*v),1),(3,1-g*(1+v),1)))
 P=Z(1)
 for t in [g,g*(1+v),g*(1+2*v)]:P*=X-t
 nod=sum(a*b*read(g,'C'*j+'NN'+op) for j,a in enumerate(P)for op,b in B.tail(g,X,True))
 assert (L.degree(),tri.degree(),nod.degree())==(3,9,3);return L.resultant(tri),L.resultant(nod)
def main():
 C=json.loads((R/'controls.json').read_text())
 for record,fn,N in zip(C,[lost,cancel,lambda g:vert(g,1),lambda g:vert(g,2)],[115,190,106,118]):
  fs=[primitive(B.interpolate(a))for a in zip(*(fn(g)for g in range(2,N+2)))]
  assert [f.degree()for f in fs]==record['degree'] and [sha(f)for f in fs]==record['original'] and primitive(fs[0].gcd(fs[1]))==X**record['power']
  print(record['case'],N,'complete integer diagonal specializations, all full resultant degrees and both original coefficient hashes identical')
 print('nested ring elimination separately interpolated at ten first-ratio values per diagonal; no root or pole specialized')
if __name__=='__main__':main()
