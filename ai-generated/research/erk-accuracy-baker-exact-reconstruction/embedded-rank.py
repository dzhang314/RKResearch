"""Exact obstruction or reconstruction of the embedded output on fixed support."""
from reconstruct import *
from collections import defaultdict
if __name__=='__main__':
 from core import gzread
 z=gzread('exact-tables.json.gz')['Baker10-nearby'];r,T=load(z);f=F(r);A,b=T;c=clocks(r,T);src=json.load(open('source-decimals.json'))
 J=[i for i,x in enumerate(map(Q,src['embeddedDifference']))if x]
 assert J==[i for i,x in enumerate(b)if any(x)]
 def mul(v,k):return tuple(f.mul(a,f.power(x,k))for a,x in zip(v,c))
 C=[];labels=[]
 def add(label,v):
  row={j:v[i]for j,i in enumerate(J)if any(v[i])}
  C.append((label,row,f.zero));labels.append(label)
 for k in range(9):add(('moment',k),tuple(f.power(x,k)for x in c))
 for k,a in ((6,0),(6,1),(7,0)):
  v=tuple(f.dot(row,[f.power(x,k)for x in c])for row in A)
  add(('clock-extended',k,a),mul(v,a))
 R,F0=eliminate(f,C,len(J),False)
 print('sampled exact embedded order9 functional rank',len(R),'of',len(J),flush=True)
 if not F0:
  dump('embedded-rank.json',dict(scope='Distinct embedded ordinary order9 with the archived support on this exact nearby high tableau is impossible. Every order9 weight difference must annihilate these rooted-tree columns. Exact sample already full rank.',rank=len(R),support=J,treeColumns=labels))

 else:raise ArithmeticError('sampled rank did not decide the embedded output')
