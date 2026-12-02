"""Absolute K(z) arithmetic and a symmetric two-fourth trace; no roots chosen from a partial splitting algebra."""
from pathlib import Path
import sys
from itertools import permutations
R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/'sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs'))
from wide import curve,field,reducer,Bi
from flint import nmod_poly as PP,fq_default_ctx as FC
def isz(a):return a.is_zero() if hasattr(a,'is_zero')else a==0
def det(A):
 t=0
 for v in permutations(range(len(A))):
  d=(-1)**sum(i>j for h,i in enumerate(v)for j in v[h+1:])
  for i,j in enumerate(v):d=d*A[i][j]
  t=t+d
 return t
def alg(F,mod):
 n=len(mod);o,e=F(0),F(1)
 class V:
  def __init__(self,v=0):
   if isinstance(v,V):self.t=v.t;return
   self.t=tuple(v)if isinstance(v,(list,tuple))else ((v if isinstance(v,type(o)) else F(v)),)+(o,)*(n-1)
   assert len(self.t)==n
  def __add__(self,b):return V([h+k for h,k in zip(self.t,V(b).t)])
  __radd__=__add__
  def __neg__(self):return V([-h for h in self.t])
  def __sub__(self,b):return self+-V(b)
  def __rsub__(self,b):return V(b)+(-self)
  def __mul__(self,b):
   bb=V(b).t;s=[o]*(2*n-1)
   for i,a in enumerate(self.t):
    for j,x in enumerate(bb):s[i+j]+=a*x
   for i in range(2*n-2,n-1,-1):
    for j,x in enumerate(mod):s[i-n+j]-=x*s[i]
   return V(s[:n])
  __rmul__=__mul__
  def __pow__(self,n0):
   assert n0>=0;a=self;b=V(1)
   while n0:
    if n0%2:b=b*a
    a=a*a;n0//=2
   return b
  def is_zero(self):return all(isz(h)for h in self.t)
  def __eq__(self,b):return (self-V(b)).is_zero()
  def inv(self):
   M=[(self*V([e if i==j else o for i in range(n)])).t for j in range(n)];d=det(M);assert not isz(d)
   return V([(-1)**j*det([list(r[1:])for i,r in enumerate(M)if i!=j])/d for j in range(n)])
  def __truediv__(self,b):return self*V(b).inv()
  def __rtruediv__(self,b):return V(b)*self.inv()
 return V,V([o,e]+[o]*(n-2))
def runhead(F,q,u,z):
 o,e=F(0),F(1);I=7*q;c=3*q;m=2*I-6+z;pr=I*I-I*(6-z)+z*z-6*z+3
 def head(a,b):return curve.head(q,u,a,b,F,lambda v:e/v)
 def diff(h):return h['Y']-m*h['D']
 a,b=diff(head(o,o)),diff(head(o,e));s=-a/(b-a);H=[u,2-u,I,s-I,c];g=head(H[2],H[3]);D,Y=g['D'],g['Y'];assert not isz(D)and Y==m*D;S=[D*pr,-Y,D];B=g['B'](S[0])
 # K2(h)=6D L2(I-h) -(I-h-z)B(h).  Scaling by 6D keeps both the fourth roots.
 K2=[3*D*(I*I-2*I-1)-(I-z)*B[0],3*D*(2-2*I)+B[0]-(I-z)*B[1],3*D+B[1]]
 assert not isz(K2[2])and not isz(curve.ev(K2,I));E=[v/K2[2]for v in K2];M=g['m'];L=g['L'];l3=L(3);U=curve.fac(H[:4]);uc=curve.ev(U,c);w=g['sc'];Fc=uc/w;ap=M(3,curve.mul(E,l3))
 psi=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));dp=psi(l3);rk3=[];rk2=[];G=[o]*4+[Fc]
 for i,h in enumerate(H):
  if i==4:A,d,den=w*ap,w*dp,uc
  else:
   f=curve.fac(H[:i]+H[i+1:4]);fc=curve.ev(f,c);den=uc*curve.ev(f,h);A=uc*M(3,curve.mul(E,f))-w*ap*fc;d=uc*psi(f)-w*dp*fc
  assert not isz(den*curve.ev(E,h)*curve.ev(S,h));j=A/(den*curve.ev(E,h));rk3.append(j);rk2.append((curve.ev(B,h)*j+d/den)/curve.ev(S,h))
 Q,r=alg(F,E[:2]);t=-Q(E[1])-r;lt=lambda v:Q(v);U0=M(3,[e])-sum(rk3,o);U1=M(3,[o,e])-sum((w*h for w,h in zip(rk3,H)),o);G0=M(3,l3)-sum((w*f for w,f in zip(rk3,G)),o);G1=M(3,[o]+l3)-sum((w*f*h for w,f,h in zip(rk3,G,H)),o)
 v=(Q(U1)-t*Q(U0))/(r-t);vG=(Q(G1)-t*Q(G0))/(r-t);F3=vG/v
 v2=curve.ev(list(map(Q,B)),r)*v/curve.ev(list(map(Q,S)),r);Z=[Q(1),r,F3];mods=[[e],[o,e],l3];old=[[e]*5,H,G]
 trace=lambda v:2*v.t[0]-E[1]*v.t[1]
 A=[[M(2,curve.mul(f1,f2))-sum((w*k*l for w,k,l in zip(rk2,old[i],old[j])),o)-trace(v2*Z[i]*Z[j])for j,f2 in enumerate(mods)]for i,f1 in enumerate(mods)]
 assert not isz(det(A));return s,K2,E,S,det(A)
def main():
 from hashlib import sha256
 from fractions import Fraction
 N=field.nf;q0=field.q;u0=field.u;K,z=alg(N,list(map(N,[4,3,-6])));q,u=K(q0),K(u0);assert (z**3-6*z*z+3*z+4).is_zero();s,K2,E,S,G=runhead(K,q,u,z)
 places=[(233,85,86,189),(65537,3669,4081,46397)];red=reducer([(p,q,u)for p,q,u,_ in places])
 def re(t,i,za):
  p=places[i][0];return sum((int(red(Bi({(0,0):a}))[i][0])*pow(za,j,p)for j,a in enumerate(t.t)),0)%p
 for i,(p,qa,ua,za)in enumerate(places):
  assert PP([4,3,-6,1],p)(za)==0 and PP([3,-12,3],p)(za)!=0;f=PP([int(a.p)*pow(int(a.q),-1,p)for a in field.N],p);assert f((qa+ua)%p)==0 and f.derivative()((qa+ua)%p)!=0
  F=FC(p,1,fq_type='FQ_NMOD');sr,kr,er,tr,gr=runhead(F,F(qa),F(ua),F(za));lift=[s,*K2,*E,*S,G];got=[sr,*kr,*er,*tr,gr];assert all(F(re(a,i,za))==b for a,b in zip(lift,got))
  val=lambda a:int(a.polynomial()[0]);print(p,'simple ordered-field and marked cubic place; sum, fourth LC, fourth at sink, nonzero Gram',val(sr),val(kr[-1]),val(curve.ev(kr,7*F(qa))),val(gr))
 text=';'.join(repr(a)for f in [s,*K2,*E,*S,G]for a in f.t);print('eleven original K(z) coordinates, triangular basis over exact degree-16 K, full rational coefficient digest',sha256(text.encode()).hexdigest())
if __name__=='__main__':main()
