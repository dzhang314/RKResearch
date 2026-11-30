from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-one-front-coprime-full-clock-finite'))
from heads import *
from coprime_one_front_finiteness import tail
from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx
import time
def div(f,d):
 b,rr=exdiv(f,d);assert not rr;return b
@lru_cache(None)
def raw():
 Et,Ea,D,q0,q1,Gu,ds=cc.setup_front(True,0);a=expr(ds[5]);lin=(3*s-1)/2
 E=div(plug(Et,0,lin),s-a);assert E==div(plug(Ea,0,lin),s-a)
 q0,q1=[div(x,s-a) for x in (q0,q1)]
 _,_,_,F,*_=tail(True,0,True);f0,f1,f2=co(F,0);assert not can(f1+2*f2)
 N=div(can(f2-f0),(s-a)**2);D=div(f2,g*g*(s-a)**2)
 return E,q0,q1,N,D,ds
def coeffn(f,i,j):
 R=f.context();return R.from_dict({tuple(0 if k==i else t for k,t in enumerate(e)):a for e,a in f.to_dict().items() if e[i]==j})
def evpol(f,i,x):
 C=x.context();out=C.constant(0)
 for j in range(f.degrees()[i],-1,-1):out=out*x+coeffn(f,i,j)
 return out
def der(P,k):
 for i in range(k):P=[j*v for j,v in enumerate(P)][1:]
 return P
def mulplain(a,b):
 z=a[0]*0;c=[z]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for k,y in enumerate(b):c[j+k]=c[j+k]+x*y
 return c
def polval(P,x):
 out=0*x
 for a in P[::-1]:out=out*x+a
 return out
def starmod(p,v,sh=3,verbose=True):
 E,q0,q1,N,D,ds=raw();C=nmod_mpoly_ctx.get(('T','w'),p);T,g=C.gens();s=T-sh*g;one=C.constant(1);o=one-1;y=(3*s-1)*pow(2,-1,p);a=(2+2*v)%p;q=(2-2*v)%p
 def asC(z):
  out=C.constant(0)
  for (j,i,k,n,t),c in z.to_dict().items():
   assert not (j or n);out+=int(c.p)*pow(int(c.q),-1,p)%p*pow(v,t,p)*s**i*g**k
  return out
 e=asC(E);lead=coeffn(e,1,e.degrees()[1]);assert lead.is_constant();e*=pow(int(lead.leading_coefficient()),-1,p);en=e.degrees()[1];red=lambda f:red0(f)
 def red0(f):
  while f and f.degrees()[1]>=en:
   j=f.degrees()[1];f-=coeffn(f,1,j)*g**(j-en)*e
  return f
 def prod(*m):
  out=one
  for z in m:out=red(out*z)
  return out
 def addA(a,b):
  return [(a[j] if j<len(a) else o)+(b[j] if j<len(b) else o) for j in range(max(len(a),len(b)))]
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
 LL=nmod_poly(L,p);LL=LL/LL.leading_coefficient();phi=[int(c) for c in LL.coeffs()];W=nmod_poly([sum(phi[j]*pow(j-i,-1,p) for j in range(i+1,5)) for i in range(4)],p);wi=W.xgcd(LL);assert wi[0]==1;wil=[one*int(c) for c in wi[1].coeffs()]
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
 x=1-g;t=1-2*g;qt,qx=ql(t),ql(x);ni=pow(2,-1,p);di=pow(6,-1,p);l4=70
 ls,ls1,ls2,ls3=[va(der(L,j),t) for j in range(4)]
 gs,gy,ga=prod(g,s),prod(g,y),a*g
 us=prod(qt,qt,d)-prod(q1,q1,n)
 uh=prod(qt,prod(ls,d,d)+ni*prod(ls2,n,d)+l4*prod(n,n))-prod(q1,n,prod(ls1,d)+di*prod(ls3,n))
 k9=2*prod(g,g,d)-n;rrx=prod(k9,va(L,x),us);rrt=prod(g,g,qx,uh);rho=[prod(-t,rrx)+prod(x,rrt),rrx-rrt]
 G=[one]
 for j in [ga,gs,gy,x]:G=mulA(G,[-j,one])
 G=mulA(G,[prod(d,t,t)-n,-2*prod(d,t),d]);V=qr(mulA(mulA(rho,mulA([q0,q1],[q0,q1])),wil))
 f=det4([qr([o]*j+G) for j in range(3)]+[V])
 def norm(f):
  h=e.resultant(f,1);dic=h.to_dict();assert all(not k[1] for k in dic);return nmod_poly([int(dic.get((j,0),0)) for j in range(1+h.degrees()[0])],p)
 F=norm(f);Npole=sum(L[i]*prod(*([-q0]*i+[q1]*(4-i))) for i in range(5));gauss=lambda z:va(L,z)
 guards=[('diag',g),('tailJ2',d),('q1',q1),('pole',Npole),('sA',s-a),('squiet',s-q),('ya',y-a),('ys',y-s),('hs',asC(term(ds[-1],__import__('coprime_generic_front').s))),('qa',ql(ga)),('qs',ql(gs)),('qy',ql(gy)),('qx',qx),('qpair',us),('k9',k9),('pairrepeat',n),('end-pair',n-prod(g,g,d))]
 for idx,z0 in enumerate((ga,gs,gy)):
  guards+= [('end'+str(idx),z0-x),('pair'+str(idx),prod(d,z0-t,z0-t)-n)]
 bad=nmod_poly([1],p)
 for nm,Z in guards:
  zz=norm(red(Z));assert not zz.is_zero(),nm;hh=F.gcd(zz);bad=bad*zz//bad.gcd(zz)
  if verbose and hh.degree()>0:print('intersects',nm,hh.degree(),flush=True)
 B0=F
 while (h0:=B0.gcd(bad)).degree()>0:B0=B0//h0
 print('one-front linear fifth star-star raw weights',p,v,sh,'E bideg',e.degrees(),'f bideg',f.degrees(),'N',F.degree(),'out of every guard',B0.degree(),'sqfree',B0.gcd(B0.derivative()).degree(),flush=True)
 return (e,f,F,B0,guards,red,norm,(q0,q1,n,d,ds),C)
