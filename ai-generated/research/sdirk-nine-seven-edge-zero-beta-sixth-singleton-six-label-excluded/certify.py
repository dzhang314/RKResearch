"""Original five-degree moment solve for the entire six-label nodal companion over Q(q)."""
from flint import fmpq_poly as P,fmpq as Q
from math import comb
from hashlib import sha256
D=P([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]);q=P([0,1]);T=7*q+2
I=P([1]);O=P([]);r=lambda a:a%D
def inv(a):
 g,u,_=a.xgcd(D);assert g==I and r(u*a)==I;return r(u)
def mul(a,b):
 c=[O]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=r(c[i+j]+x*y)
 return c
def moment(a):return r(sum((x*r(sum((Q(comb(i,j)*(-1)**(i-j),j+1)*r(T**j)for j in range(i+1)),O))for i,x in enumerate(a)),O))
def det3(a):return r(sum((a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]-a[2][(i+1)%3]*a[1][(i+2)%3])for i in range(3)),O))
def main():
 fixed=(6*q,8*q-2,7*q);F=[I]
 for j,v in enumerate(fixed):
  for h in fixed[:j]:inv(v-h)
  F=mul(F,[-v,I])
 f=[moment([O]*k+F)for k in range(6)];A=[[f[i+j]for j in range(3)]for i in range(3)];Y=[-f[i+3]for i in range(3)];det=det3(A);s=inv(det)
 C=[r(s*det3([[Y[i]if j==k else x for j,x in enumerate(row)]for i,row in enumerate(A)]))for k in range(3)]+[I]
 N=mul(F,C);assert all(moment([O]*i+N).is_zero()for i in range(3))
 def at(h):return r(sum((a*h**i for i,a in enumerate(N)),O))
 for z in [0*q,2*q,3*q,4*q,5*q]:inv(at(z))
 a,b=O,O
 for x in N[::-1]:a,b=r(x+b),r(a+2*b)
 norm=r(a*a+2*a*b-b*b);inv(norm)
 assert all(at(x).is_zero()for x in fixed)
 print('original matrix det unit; companion cubic exact coefficients SHA',sha256(str(C).encode()).hexdigest())
 print('three paid nodal orthogonalities, five fixed prefix units and entire quadratic-donor norm unit',sha256(str(norm).encode()).hexdigest())
if __name__=='__main__':main()
