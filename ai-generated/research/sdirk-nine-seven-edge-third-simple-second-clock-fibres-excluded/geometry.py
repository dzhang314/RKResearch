"""Polynomial cardinal reconstruction on a quadratic splitting algebra, and the original fourth Laurent coefficient."""
from tangent import parent
from aggregate import hull,ev,mul,fac
class Pair:
 F=None;s=None;v=None
 def __init__(self,a=0,b=0):
  if isinstance(a,Pair):self.a,self.b=a.a,a.b
  else:self.a=self.F(a)if isinstance(a,int)else a;self.b=self.F(b)if isinstance(b,int)else b
 def __add__(self,o):o=Pair(o);return Pair(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return Pair(-self.a,-self.b)
 def __sub__(self,o):return self+-Pair(o)
 def __rsub__(self,o):return Pair(o)+(-self)
 def __mul__(self,o):o=Pair(o);return Pair(self.a*o.a-self.v*self.b*o.b,self.a*o.b+self.b*o.a+self.s*self.b*o.b)
 __rmul__=__mul__
 def norm(self):return self.a*(self.a+self.s*self.b)+self.v*self.b*self.b
 def __truediv__(self,o):o=Pair(o);n=o.norm();assert n!=0;return self*Pair((o.a+self.s*o.b)/n,-o.b/n)
 def __rtruediv__(self,o):return Pair(o)/self
 def __eq__(self,o):o=Pair(o);return self.a==o.a and self.b==o.b
 def __pow__(self,n):
  a=Pair(1);b=self
  while n:
   if n%2:a=a*b
   b=b*b;n//=2
  return a
def physical(K,p,q,u,z,T0,T1,pi,cs):
 O,I=K(0),K(1);q,u=K(q),K(u);g=hull(q,u,z,K,lambda x:I/x)[1];old,D,Y=g['old'],g['D'],g['Y'];c=old[-1];L,M=g['L'],g['m'];E=[pi,cs,I];V=fac(old[:4]);sc=g['sc'];sig=-cs
 safe=[('oldgap',b-a)for j,a in enumerate(old)for b in old[j+1:]]+[('D',D),('sc',sc),('Uc',ev(V,c)),('delta',cs*cs-4*pi)]+[('Eold'+str(i),ev(E,h))for i,h in enumerate(old)];bad=[a for a,v in safe if v==O]
 if bad:return ('bad',bad)
 fc=ev(V,c)/sc;w=[];L3=L(3);b0,b1=g['B'](O),g['B'](I);b1=[a-b for a,b in zip(b1,b0)];Ew=M(3,mul(E,L3))/fc
 for i,h in enumerate(old):
  if i==4:a=Ew
  else:
   v=fac(old[:i]+old[i+1:4]);a=(M(3,mul(E,v))-Ew*ev(v,c))/ev(v,h)
  w.append(a/ev(E,h))
 m0=M(3,[I])-sum(w);m1=M(3,[O,I])-sum(v*h for v,h in zip(w,old));n0=M(3,L3)-w[-1]*fc;n1=M(3,[O]+L3)-w[-1]*fc*c
 Pair.F=K;Pair.s=sig;Pair.v=pi;r=Pair(0,1);s=Pair(sig)-r;pr=lambda fs:[Pair(a)for a in fs];wr=(Pair(m1)-s*m0)/(r-s);nr=(Pair(n1)-s*n0)/(r-s)
 if wr.norm()==O:return ('bad',['R3fourth'])
 Fr=nr/wr;gf=[O,-Y,D];gr=ev(pr(gf),r);tr=lambda v:2*v.a+sig*v.b
 def read(scoef,bb):
  psi=lambda v:M(2,mul(scoef,v))-M(3,mul(bb,v));dc=psi(L3)/fc;out=[]
  for i,h in enumerate(old):
   if i==4:d=dc
   else:
    v=fac(old[:i]+old[i+1:4]);d=(psi(v)-dc*ev(v,c))/ev(v,h)
   out.append(d+ev(bb,h)*w[i])
  return out,ev(pr(bb),r)*wr
 w0,v0=read(gf,b0);w1,v1=read([I],b1);gs=[ev(gf,h)for h in old];fcv=[O]*4+[fc];c0=[a-k*b for a,b,k in zip(w0,w1,gs)];d0=v0-gr*v1
 if T0==O:
  T=sum(x*g for x,g in zip(c0,gs))+tr(d0*gr);n=-sum(b*v for b,v in zip(c0,fcv))-tr(d0*Fr);R=M(2,mul(L3,L3))-sum(a*v*v for a,v in zip(w1,fcv))-tr(v1*Fr*Fr)
  assert M(2,[I])==sum(w1)+tr(v1)and M(2,[O,I])==sum(a*h for a,h in zip(w1,old))+tr(v1*r)and M(2,L3)==sum(a*v for a,v in zip(w1,fcv))+tr(v1*Fr)
  assert sum(c0)+tr(d0)==O and sum(a*h for a,h in zip(c0,old))+tr(d0*r)==O
  assert T==O and sum(a*h*h for a,h in zip(c0,old))+tr(d0*r*r)==O
  m1=sum(a*h*g for a,h,g in zip(c0,old,gs))+tr(d0*r*gr);m2=sum(a*h*h*g for a,h,g in zip(c0,old,gs))+tr(d0*r*r*gr);n1=-sum(a*h*k for a,h,k in zip(c0,old,fcv))-tr(d0*r*Fr);v=-m1*m1*R-m2*n*n+2*m1*n*n1
  return ('infinite',v)
 tau=T1/T0;vden=Pair(tau)+gr;bad=['Sold'+str(i)for i,k in enumerate(gs)if tau+k==O];bad+=['Sfourth']if vden.norm()==O else []
 if bad:return ('bad',bad)
 W=[(tau*b+a)/(tau+k)for a,b,k in zip(w0,w1,gs)];Z=(Pair(tau)*v1+v0)/vden
 def res(j,v,n):return M(2,[O]*j+v)-sum(a*h**j*k**n for a,h,k in zip(W,old,fcv))-tr(Z*r**j*Fr**n)
 m0=res(0,[I],0);m1=res(1,[I],0);n0=res(0,L3,1);n1=res(1,L3,1);QQ=res(0,mul(L3,L3),2);m2=(Y*m1-tau*m0)/D
 return ('finite',(m0*m2-m1*m1)*QQ-(m2*n0*n0-2*m1*n0*n1+m0*n1*n1))
