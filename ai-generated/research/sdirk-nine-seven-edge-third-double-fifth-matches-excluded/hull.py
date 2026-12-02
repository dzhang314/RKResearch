"""Three true marked-fifth types over the original coefficient field. E(x)=x²−s x+v."""
from pathlib import Path
import sys
from math import comb,factorial
from itertools import combinations
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover';sys.path.insert(0,str(pre))
from pencil import ca
def mul(a,b):return [sum((a[i]*b[k-i]for i in range(max(0,k+1-len(b)),min(len(a),k+1))),0)for k in range(len(a)+len(b)-1)]
def ev(f,t):
 y=0
 for v in reversed(f):y=y*t+v
 return y
def fac(l):
 v=[1]
 for k in l:v=mul(v,[-k,1])
 return v
def hull(q,u,z,cn,iv):
 O,one=cn(0),cn(1);I=7*q;T=I+2;c=3*q;nom=4*q;_,a=ca(q,u,z,cn,iv,4);D,Y=a['dy'];old=a['ys']
 L=lambda n:[sum((cn(comb(n,j)*comb(j,k)*(-1)**(n-j))*iv(cn(factorial(j)))for j in range(k,n+1)),O)for k in range(n+1)];mm=[[sum((cn(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k))*iv(cn(factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),O)for j in range(9-n)]for n in range(8)]
 mu=lambda n,f:sum((w*v for w,v in zip(mm[n],f)),O);L3,L4=L(3),L(4);la=mm[7][0];L3c=mul([-c,one],L3);n0,n1=mu(3,L3c),mu(3,[O]+L3c)
 def B(tau):
  S=[tau,-Y,D];rho=mu(2,mul(S,L4))*iv(la);th=(mu(2,mul(S,L3c))-rho*n0)*iv(n1-nom*n0);return [rho-nom*th,th]
 def case(i,j):
  if j<5:return Y-D*(old[i]+old[j]),D*old[i]*old[j]
  if i<5:
   r=Y-D*old[i];tau=old[i]*r;bb=B(tau);return D*bb[0]+r*bb[1],tau
  tau=(Y*mu(2,[O]+L4)-D*mu(2,[O,O]+L4))*iv(mu(2,L4));return mu(2,mul([tau,-Y,D],L3c)),tau
 return case,dict(L=L,m=mu,old=old,D=D,Y=Y,B=B,Fc_num=a['Fc_num'],sc=a['sc'],I=I)
def cases():return list(combinations(range(5),2))+[(i,5)for i in range(5)]+[(5,5)]
