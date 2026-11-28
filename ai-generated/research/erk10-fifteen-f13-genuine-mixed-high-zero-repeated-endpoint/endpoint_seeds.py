from scalars import *
W=quads(8)
assert len(W)==42
with open('endpoint_meshes.txt','w')as f:
 print(len(W),file=f)
 for j,w in enumerate(W,1):
  x=tuple(t for t in w if t)
  # Positive probes include the second endpoint's aggregate.
  g=[I(t*Hprime(x,t))for t in x]
  assert all(g)
  assert all(sum(k*pow(t,s,p)for k,t in zip(g,x))%p==0 for s in range(1,8))
  print(j,w[0],file=f)
  for a in (x,tuple(w[t]for t in x),g):print(*a,file=f)
print('all anchored endpoint meshes',len(W),'zero endpoint pooled mass',sum(not w[1]for w in W))
