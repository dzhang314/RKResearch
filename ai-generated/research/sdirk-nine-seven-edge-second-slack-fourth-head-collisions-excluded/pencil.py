"""Cleared free-fifth third/fourth/terminal rank pencil; uppercase formal variable is represented by coefficient lists."""
from math import factorial,comb,prod
from itertools import combinations

def rows(q,u,z,x,rat,red,inv,pi=0):
 # Generic coefficient domain, polynomial model variable is X (represented by lists).
 v=2-u;t,c,a,e,r,I=[j*q for j in range(2,8)];s=8*q-2;T=I+2;be=1+q*(2-q)
 def add(A,B):return[red((A[i]if i<len(A)else 0)+(B[i]if i<len(B)else 0))for i in range(max(len(A),len(B)))]
 def scale(f,a):return[red(a*h)for h in f]
 def mul(A,B):return [red(sum(A[k]*B[j-k]for k in range(max(0,j+1-len(B)),min(j+1,len(A)))))for j in range(len(A)+len(B)-1)]
 def ev(f,j):
  o=0
  for b in f[::-1]:o=red(o*j+b)
  return o
 def nod(hh):
  f=[1]
  for h in hh:f=mul(f,[-h,1])
  return f
 L=lambda n:[sum(comb(n,j)*comb(j,k)*(-1)**(n-j)*rat(1,factorial(j))for j in range(k,n+1))for k in range(n+1)]
 A3=L(3);A4=L(4)
 mom=[[(red(sum(comb(n,a)*comb(j,k)*(-1)**(n-a+j-k)*rat(factorial(k),factorial(k+a+1))*T**(k+a)for a in range(n+1)for k in range(j+1))))for j in range(10-n)]for n in range(8)]
 mu=lambda n,f:red(sum(w*y for w,y in zip(f,mom[n])))
 la=mom[7][0];nu=lambda a,b:mu(3,mul(nod([a,b]),A3));ivla=inv(la);ivnu=inv(nu(c,a));hs=[u,v,t,z];U=nod(hs);uc=ev(U,c);sc=red(mu(4,U)*ivla);MN=mu(3,mul([-a,1],U));KJ=[red((c*MN-sc*nu(0,a))*ivnu),red((-MN+sc*mu(3,mul([-a,1],A3)))*ivnu)]
 G=red(-mu(3,add(U,mul(KJ,A3)))*ivla);K=add(add(U,mul(KJ,A3)),scale(A4,G));m0=mu(2,K);den=mu(2,[0]+K);Y=mu(2,[0,0]+K);S=[red(den*pi),-Y,den]
 rho=red(mu(2,mul(S,A4))*ivla);fun=lambda f:red(mu(2,mul(S,f))-rho*mu(3,f));k0,k1=fun(A3),fun([0]+A3);ans=[]
 for i,h in enumerate(hs+[c,a,x]):
  if i<4:
   D=nod(hs[:i]+hs[i+1:]);Z=red((c-h)*(uc*mu(3,mul(D,nod([x,a])))-sc*nu(x,a)*ev(D,c)))
   V=red((h-a)*uc*((h-x)*(c-h)*(fun(D)+KJ[1]*k0)-ev(KJ,h)*((x+c-h)*k0-k1)))
  elif i==4:Z=red(sc*nu(x,a));V=red((c-a)*sc*(k1-x*k0))
  elif i==5:Z=red((c-a)*mu(3,mul(U,[-x,1]))-sc*nu(x,a));V=0
  else:Z=-nu(c,a);V=red((x-a)*(c*k0-k1));
  W=red(rho*Z+V);dh=ev(S,h);hh=I-h;pp=ev(L(2),hh)
  A=red((2*hh-(hh-4)*pp)*W+3*pp*dh*Z);B0=red(4*hh*W);B1=red((hh-4)*W-3*dh*Z)
  kk=1 if i!=4 else sc
  g=red(-ev(A3,h)) if i<4 else red(uc-sc*ev(A3,h)) if i==4 else red(-ev(U,a)*nu(c,x)-Z*ev(A3,a)) if i==5 else red(-ev(U,x)-ev(KJ,x)*ev(A3,x))
  if i==5:B0=red(4*hh*rho);B1=red((hh-4)*rho-3*dh)
  if i==6:kk=ev(KJ,x)
  ans.append([red(kk*A),red(kk*hh*A),red(g*B0),red(g*B1)])
 return ans,dict(k0prime=m0,y=(Y,den),J=KJ,G=G,mu4=sc,Uc=uc)
def det(A,red):
 if len(A)==1:return A[0][0]
 return red(sum((-1)**j*a*det([r[:j]+r[j+1:]for r in A[1:]],red)for j,a in enumerate(A[0])))
