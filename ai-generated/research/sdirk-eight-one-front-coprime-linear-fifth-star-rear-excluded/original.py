from geometry import *
from flint import fmpq_mpoly_ctx,fmpq
from math import lcm,factorial
import json,gzip,os
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
def exact(sh=3):
 e0,q0,q1,N,D,ds=raw();C=fmpq_mpoly_ctx.get(('T','w','v'));T,g,v=C.gens();rel=v*v-fmpq(1,2);can=lambda h:divmod(h,rel)[1];s=T-sh*g;one=C.constant(1);o=one-1;y=(3*s-1)/2;a=2+2*v;q=2-2*v
 def asC(z):
  out=o
  for (j,i,k,n,t),c in z.to_dict().items():assert not (j or n);out+=c*v**t*s**i*g**k
  return can(out)
 def inv(v0):
  dic=v0.to_dict();assert all(i==j==0 for i,j,k in dic);a=dic.get((0,0,0),0);b=dic.get((0,0,1),0);return (a-b*v)/(a*a-b*b/2)
 e=asC(e0);en=e.degrees()[1];e=can(e*inv(coeffn(e,1,en)))
 def red(z):
  f=can(z)
  while f and f.degrees()[1]>=en:
   j=f.degrees()[1];f=can(f-coeffn(f,1,j)*g**(j-en)*e)
  return f
 def prod(*m):
  out=one
  for z in m:out=red(out*z)
  return out
 def mulA(a,b):
  out=[o]*(len(a)+len(b)-1)
  for j,x0 in enumerate(a):
   for k,y0 in enumerate(b):out[j+k]+=prod(x0,y0)
  return out
 def va(P,x0):
  out=o
  for a0 in P[::-1]:out=red(out*x0+a0)
  return out
 n,d=map(lambda f:red(asC(f)),(N,D));q0,q1=map(lambda f:red(asC(f)),(q0,q1));q0=prod(g,q0);L=[1,-20,90,-140,70];ql=lambda j:prod(q1,j)+q0
 from flint import fmpq_poly
 LL=fmpq_poly(L);LL=LL/LL.leading_coefficient();phi=LL.coeffs();W=fmpq_poly([sum(phi[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);wi=W.xgcd(LL);assert wi[0]==1;wil=[one*c for c in wi[1].coeffs()]
 def qr(A):
  A=A.copy()
  for j in range(len(A)-1,3,-1):
   c=A[j]
   for i in range(4):A[j-4+i]-=phi[i]*c
  return (A+[o]*4)[:4]
 def det4(C):
  def m(r1,r2,c1,c2):return prod(C[c1][r1],C[c2][r2])-prod(C[c1][r2],C[c2][r1])
  out=o
  for i,j in itertools.combinations(range(4),2):
   k,l=[v0 for v0 in range(4) if v0 not in (i,j)];out+=(-1)**(i+j+1)*prod(m(0,1,i,j),m(2,3,k,l))
  return out
 x=1-g;t=1-2*g;qt,qx=ql(t),ql(x);ni=fmpq(1,2);di=fmpq(1,6);l4=70
 ls,ls1,ls2,ls3=[va(der(L,j),t) for j in range(4)]
 gs,gy,ga=prod(g,s),prod(g,y),prod(a,g)
 us=prod(qt,qt,d)-prod(q1,q1,n);uh=prod(qt,prod(ls,d,d)+ni*prod(ls2,n,d)+l4*prod(n,n))-prod(q1,n,prod(ls1,d)+di*prod(ls3,n))
 k9=2*prod(g,g,d)-n;rrx=prod(k9,va(L,x),us);rrt=prod(g,g,qx,uh);rho=[prod(-t,rrx)+prod(x,rrt),rrx-rrt]
 G=[one]
 for j in [ga,gs,gy,x]:G=mulA(G,[-j,one])
 G=mulA(G,[prod(d,t,t)-n,-2*prod(d,t),d]);V=qr(mulA(mulA(rho,mulA([q0,q1],[q0,q1])),wil));f=det4([qr([o]*j+G) for j in range(3)]+[V])
 print('original E and inner',e.degrees(),f.degrees(),len(e.to_dict()),len(f.to_dict()),flush=True);Npole=sum(L[i]*prod(*([-q0]*i+[q1]*(4-i))) for i in range(5))
 guards={'diag':g,'tailJ2':d,'q1':q1,'pole':Npole,'sA':s-a,'squiet':s-q,'ya':y-a,'ys':y-s,'hs':asC(term(ds[-1],__import__('coprime_generic_front').s)),'qa':ql(ga),'qs':ql(gs),'qy':ql(gy),'qx':qx,'qpair':us,'k9':k9,'pairrepeat':n,'end-pair':n-prod(g,g,d)}
 for idx,z0 in enumerate((ga,gs,gy)):guards['end'+str(idx)]=z0-x;guards['pair'+str(idx)]=prod(d,z0-t,z0-t)-n
 return {'E':e,'f':f,**guards}
def basepol(m):
 den=1;a=m.to_dict()
 for (T,w,v),c in a.items():assert v in (0,1);den=lcm(den,int(c.q)*(2 if v else 1))
 d={(T,w,v):int(c.p)*(den//(int(c.q)*(2 if v else 1))) for (T,w,v),c in a.items()};return den,d,sum(map(abs,d.values()))
def liftbase(z,p,delta):
 C=nmod_mpoly_ctx.get(('T','w'),p);u={}
 for (t,w,v),b in z.items():e=t,w;u[e]=(u.get(e,0)+b*(delta if v else 1))%p
 return C.from_dict(u)
