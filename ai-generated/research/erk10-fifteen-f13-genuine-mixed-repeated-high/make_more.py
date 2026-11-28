from scalars import *
for n in (8,9):
 W=quads(n)
 with open(f'mesh{n}.txt','w')as f:
  print(len(W),n,file=f)
  for j,w in enumerate(W,1):
   x=tuple(t for t in w if t)
   r=[I(t*Hprime(x,t))for t in x]
   assert all(r)
   print(j,w[0],file=f)
   for a in (x,tuple(w[t]for t in x),r): print(*a,file=f)
 print(n,len(W),'W1=0',sum(not w[1]for w in W))
