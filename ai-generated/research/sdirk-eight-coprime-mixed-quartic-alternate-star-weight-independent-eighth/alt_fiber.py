"""Exact q-fiber saturation over its original terminal number field, before any finite comparison."""
from alt import *
from fibers import NF
from flint import fmpq_poly as Qq
def qrows(z):
 d=z.to_dict();assert all(not(i or v or w) for i,j,k,v,w in d)
 return [Qq([d.get((0,j,k,0,0),0) for k in range(z.degrees()[2]+1)]) for j in range(z.degrees()[1]+1)]
def divide(E,A,B):
 A=E.tr(A);B=E.mon(B);H=[Qq([])]*(len(A)-len(B)+1)
 for j in range(len(H)-1,-1,-1):
  c=A.pop();H[j]=c
  for i,v in enumerate(B[:-1]):A[j+i]-=E.mul(c,v)
 assert not E.tr(A);return E.mon(H)
def run():
 F,J,H=planes();_,G=spectra();gf=dict(source()[-1]);results=[]
 assert sorted((f.degree(),v) for f,v in G.factor()[1])==[(4,60),(6,12),(9,3),(12,6)]
 for f,j in G.factor()[1]:
  d=f.degree();E=NF(f);read=lambda z:E.tr([h%E.n for h in qrows(z)])
  tag={4:'n',6:'lcT',9:'pivot',12:'a'}[d];q=read(gf[tag]);A=E.mon(read(F))
  if d in (4,6):assert not q;print('original terminal field entire physical guard zero',d,tag,flush=True);continue
  assert len(A)==6;w=A
  for i in range(1 if d==9 else 2):
   c=E.gcd(w,q);assert len(c)==2;w=divide(E,w,c)
  assert len(E.gcd(w,q))==1
  # Exact number-field emptiness via a smaller rational quotient in q.
  ok=E.gcd(E.gcd(w,read(J)),read(H));print('exact characteristic-zero q-fiber after saturation, original and final degrees',d,tag,len(w)-1,len(ok)-1,flush=True);assert len(ok)==1;results.append((f,w))
 return results
if __name__=='__main__':run()
