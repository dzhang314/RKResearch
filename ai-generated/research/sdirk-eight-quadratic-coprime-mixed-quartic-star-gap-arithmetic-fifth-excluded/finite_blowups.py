"""Lower bound original finite fourth-resultant exponents using lifted actual guard centers, never residues alone."""
from reduced_centers import *
def qrep(T,n):
 nn=U(n);a,b=nn,T;u,v=U([]),U([1]);vmax=(nn.degree()+1)//2
 while b and b.degree()>vmax:
  q,r=divmod(a,b);a,b=b,r;u,v=v,u-q*v
 assert b and not((v*T-b)%nn) and v.gcd(nn).degree()==0
 d=lcm(int(b.denom()),int(v.denom()));A=(b*d).numer();B=(v*d).numer();co=gcd(int(A.content()),int(B.content()));return U(A//co),U(B//co)
def transform(fr,n,T,K,inf=False):
 nn=U(n);M=nn**(K+1);r=[U([]) for _ in range(K+1)];bb=U([1])
 if inf:fr=fr[::-1];A=U([]);B=U([1])
 elif not T:A=U([]);B=U([1])
 else:A,B=qrep(T,n)
 if not A:
  for j,q in enumerate(fr[:K+1]):r[j]=U(q)%M
 else:
  r[0]=U(fr[-1])%M
  for j in range(1,len(fr)):
   bb=bb*B%M
   for k in range(min(j,K),0,-1):r[k]=(r[k]*A+r[k-1])%M
   r[0]=(r[0]*A+U(fr[-1-j])*bb)%M
 out={}
 for j,co in enumerate(r):
  for k in range(K-j+1):
   if not co:break
   w=co%nn
   if w:out[k,j]=w
   co=co.derivative()/(k+1)
 return out
