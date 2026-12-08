#!/usr/bin/env python3
"""Exact host-coefficient contradiction at the pinned first-twelve place."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from functools import reduce
from itertools import combinations
def check(P, r,t, ys):
 def tr(a):
  a=[x%P for x in a]
  while len(a)>1 and not a[-1]:a.pop()
  return a
 def add(a,b):return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
 def sc(a,s):return tr([x*s for x in a])
 def sub(a,b):return add(a,sc(b,-1))
 def mul(a,b):
  z=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%P
  return tr(z)
 def div(a,b):
  a=tr(a); q=[0]*max(1,len(a)-len(b)+1)
  while any(a) and len(a)>=len(b):
   k=a[-1]*pow(b[-1],-1,P)%P; d=len(a)-len(b);q[d]=k
   a=sub(a,[0]*d+sc(b,k))
  return tr(q),a
 def ev(a,x):return reduce(lambda v,c:(v*x+c)%P,a[::-1],0)
 def comp(a,b):return reduce(lambda v,c:add(mul(v,b),[c]),a[::-1],[0])
 def invmod(a,b):
  x,y,s,u=b,a,[0],[1]
  while any(y):
   q,z=div(x,y); x,y,s,u=y,z,u,sub(s,mul(q,u))
  assert len(x)==1 and x[0]
  return div(sc(s,pow(x[0],-1,P)),b)[1]
 def gcd(a,b):
  while any(b):a,b=b,div(a,b)[1]
  return sc(a,pow(a[-1],-1,P))
 F=[0,-1,20,-120,300,-330,132]
 # Forward L = integral divided difference minus exact terminal part.
 L=[sum(F[n]*pow(n-i,-1,P) for n in range(i+1,len(F)))%P for i in range(len(F)-1)]
 Ft=F[:];Ft[0]-=1
 q,rr=div(Ft,[-1,1]);assert rr==[0]
 L=sub(L,sc(q,pow(42,-1,P)))
 R=r**3*(6*r*r-15*r+10)%P
 t0=ev(F,t);tr0=ev(F,t*r%P)
 Q=tr([r*R*t0-tr0,(-R*t0+tr0)*pow(t,-1,P)])
 Fr=comp(F,[1,-1]); Qr=comp(Q,[1,-1]); Lr=sc(comp(L,[1,-1]),-1)
 assert len(Fr)==7 and len(Qr)==2 and gcd(Fr,Qr)==[1]
 E=reduce(lambda f,y:mul(f,[-(1-y),1]),ys,[1]); assert len(E)==8
 # W = (Lr*E/Qr) mod Fr, coefficients of X^j W for j=2,3,4.
 W=div(mul(mul(Lr,E),invmod(Qr,Fr)),Fr)[1]
 S=[div([0]*j+W,Fr)[1] for j in (4,3,2)]
 qs=[]
 for d in (4,5):
  qs.append(tr([(v[d] if d<len(v) else 0)*m for v,m in zip(S,(1,-2,1))]))
 print(P,'ys',ys,'Q',Q,'W',W,'quadratics',qs,'gcd',gcd(*qs))
 return qs,gcd(*qs)
# The upstream full characteristic-zero first-twelve receipt supplies
# these integral physical clock reductions at its simple 101-place.
r,t,s,x=29,16,72,35
known=[0,t,t*r%101,t*s%101,t*x%101,t*68%101,t*96%101]
assert known==[0,16,60,41,55,78,21] and len(set(known))==7
qq,gg=check(101,r,t,known)
assert qq==[[69,86,72],[90,25,48]] and gg==[1]
