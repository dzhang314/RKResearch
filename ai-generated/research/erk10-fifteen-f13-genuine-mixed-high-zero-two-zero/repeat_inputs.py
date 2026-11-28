#!/usr/bin/env python3
"""Visible-square and hidden-contact receipts in the first repeated positive chart."""
from eight import *
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
 lc,rows,tails=eight()
q8=quads(8)
assert [(k,a,b,v)for k,a,b,v in lc]==[(19,1,0,[7,7]),(39,1,0,[9,9])]
print('one-visible-pool square exits',lc)
exception=[]
with open('repeat_meshes.txt','w')as f:
 print(len(rows),len(tails),file=f)
 for id,X,W,L in rows:
  G=[(x-1)*I(x*Hprime(X,x))%p for x in X]
  S=sum(w*l*l*I(x)for x,w,l in zip(X,W,L))%p
  T=sum(w*l*I(x)for x,w,l in zip(X,W,L))%p
  U=sum(w*l*l*I(x*x)for x,w,l in zip(X,W,L))%p
  c=sum(l*g*I(x)for x,l,g in zip(X,L,G))%p
  if not S:
   assert not T and not U
   exception.append((id,tuple(X),tuple(W),tuple(L),c))
  print(id,q8[id-1][0],S,T,U,c,file=f)
  for v in (X,W,G,L):print(*v,file=f)
 for t in tails:print(*t,file=f)
assert len(exception)==1 and exception[0][0]==20 and exception[0][-1]==10
print('exceptional marked square, nominal, and square-at-0 receipts',len(exception),exception)
