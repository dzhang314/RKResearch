"""Real exact ratio Q=0 proceeds by a genuine rank-two r solution."""
from fifth_full_mesh import *
ctx.dps=170
p,s,u,r=map(Q,(".2",".1",".16",".55"))
P,W,FF,h,num,den=make_all(p,s,u,r)
B=fmpq_poly([-8,60,5])
assert (P%B).is_zero()
q=(R(3760).sqrt()-60)/10
w=[fval(v,q)/fval(W[-1],q)for v in W]
tt=fval(num,q)/fval(den,q)
mul,lp,nd,ev,ip,J,dv=ar(R)
def isolate(w,a,b):
 l,h=Q(a),Q(b)
 sl=ev(w,R(l))
 assert sl*ev(w,R(h))<0
 for j in range(300):
  m=(l+h)/2;v=ev(w,R(m))
  assert 0 not in v
  if sl*v>0:l=m
  else:h=m
 return arb(R((l+h)/2),R((h-l)/2))
a=[isolate(w,l,r)for l,r in [(".27184",".27185"),(".49604",".49605"),
 (".73188",".73189"),(".91424",".91426")]]
Y=[R(p),R(s),R(u),tt,R(r),*a,R(0),R(1)]
g=[J(nd(y for j,y in enumerate(Y)if j!=i))for i in range(len(Y))]
b=[v/prod(y-x for j,x in enumerate(Y)if j!=i)for i,(y,v)in enumerate(zip(Y,g))]
assert all(0 not in x for x in g)
assert all(abs(y-x)>R('.03')for i,y in enumerate(Y)for x in Y[:i])
assert all(abs(x)>R("1e-8")for x in b)
F,d=build(R,Y[:9],g[:9],R(1),R(1),eta=q)
assert all(0 in e and abs(e)<R("1e-75")for e in F)
don=d['don']
m=det([don[i]for i in [1,2,3]])
assert 0 in m and abs(m)<R("1e-70")
print("true rank-two r actual row; all three fifth residual enclosures <1e-75")
print("actual r taps",*[v.str(13,radius=False)for v in d['gamma'][4]])
for j in range(1,5):
 for k in range(j+1,5):
  for l in range(k+1,5):
   a0=det([don[i]for i in [j,k,l]])
   print("true donor rank", [j,k,l],a0.str(10,radius=False))
print("actual t",tt.str(15,radius=False),"physical mass magnitude minimum",min(map(abs,b)).str(12,radius=False))
