"""Independent rooted factorial words and three whole univariate-gamma sections in the short shift."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z
from math import comb
import json
D=Path(__file__).resolve().parent
op=SourceFileLoader('literalLongVerticalWords',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();g=Z([0,1]);one=Z([1]);zero=Z([])
def prim(p):
 p=p//p.content();return -p if p.leading_coefficient()<0 else p
def coeff(z):
 c=0
 from functools import reduce
 from math import gcd
 c=reduce(gcd,[int(n.content())for n in z],0)
 return [n//c for n in z]
def values(v,x):
 H=op.front(g,v);Hrev=op.tail(g,v)
 def join(a,w,b):return sum(c*d*op.rd(g,s+w+t)for s,c in a for t,d in b)
 N=[('',1)];L=join(N,'NNNNN',Hrev);cd=g*(1+x);U=[('NNC',1),('NNI',-cd)];S=join(U,'NN',Hrev);WT=[('CNN',-L),('INN',(1-cd)*L),('NNN',-S)]
 # Forward long words: reflected short W is its true row. Reflecting C gives I-C and reverses letters.
 p=Z([1])
 # coefficients are themselves entire diagonal polynomials; build every clock-mask term separately.
 cs=[g,g*(1+v),g*(1+2*v)];from itertools import combinations
 P=[('C'*(3-k),(-1)**k*prod(h))for k in range(4)for h in combinations(cs,k)]
 t1=join(P,'N',WT);t2=join(H,'NNNNN',N)*join(P,'',WT)-join(P,'NNNN',N)*join(H,'N',WT)
 F=op.cuts(g,H,5);far=[(2,1-g*(1+x),1)];const=F([(1,0,1)],far);slope=F([(1,1,0)],far)
 pp=join(P,'C',WT)*slope+join(P,'I',WT)*const
 return [t1,t2,pp]
from math import prod
def run():
 d=json.loads((D/'controls.json').read_text())
 for s in d['components']:
  v=s['v'];grid=[values(v,i)for i in (0,1,2)];cur=[]
  for j in range(3):
   a,b,c=[row[j]for row in grid];q=(c+a-2*b)//2;assert 2*q==a+c-2*b;abc=coeff([a,b-a-q,q]);want=s['input'][j];got=sorted([i,t,int(k)]for t,z in enumerate(abc)for i,k in enumerate(z)if k)
   assert got==want or sorted([i,t,-k]for i,t,k in got)==want
   cur.append(abc)
  a,b,z=cur;P=prim(a[1]*b[0]-a[0]*b[1]);Q=prim(a[1]**2*z[0]-a[1]*a[0]*z[1]+a[0]**2*z[2]);assert [list(map(int,x))for x in(P,Q)]==s['results'];assert list(map(int,prim(P.gcd(Q))))==s['gcd']
  print('literal long shift',v,'all integer gamma coefficients matched on three complete short-ratio sections; independent 2-by-2 and 3-by-3 determinant coefficients and exact gcd matched')
if __name__=='__main__':run()
