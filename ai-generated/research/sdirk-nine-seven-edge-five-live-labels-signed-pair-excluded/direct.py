"""Direct modular Sylvester determinant and original physical split endpoints: no external libraries."""
from math import comb
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def read(c,t,p):return sum(x*pow(t,i,p)for i,x in enumerate(c))%p
def rows(p,q):
 v=lambda c,x:read(c,x,p);inv=lambda x:pow(x%p,-1,p)
 assert v(D,q)==0 and v([i*e for i,e in enumerate(D)][1:],q)and D[-1]%p
 g=inv(7*q+2);sink=(1-g)%p
 # Explicit binomial expansion of the shifted Legendre basis (Rodrigues normalization).
 L=lambda n:[(-1)**(n-i)*comb(n,i)*comb(n+i,i)for i in range(n+1)]
 l4,l5=L(4),L(5);H=[(v(l4,sink)*a-v(l5,sink)*(l4[i]if i<5 else 0))%p for i,a in enumerate(l5)];assert H[-1]
 target=(2-4*g)%p;G=[(-1)**i*sum(comb(j,i)*H[j]*pow(target,j-i,p)for j in range(i,6))%p for i in range(6)];assert G[-1]
 S=[[0]*j+v+[0]*(4-j)for v in (H,G)for j in range(5)];A=[r[:]for r in S];det=1
 for i in range(10):
  j=next(j for j in range(i,10)if A[j][i]);A[i],A[j]=A[j],A[i];det=det*A[i][i]*(1 if i==j else -1)%p;s=inv(A[i][i])
  for k in range(i+1,10):
   j=A[k][i]*s%p;A[k]=[(a-j*b)%p for a,b in zip(A[k],A[i])]
 unsigned=[v(H,g*(1+j*q))for j in range(8)];assert all(unsigned[:7])and not unsigned[-1]
 print('independent prime',p,q,'direct 10x10 Sylvester',det,'original fixed levels',unsigned)
 return p,S,unsigned
if __name__=='__main__':rows(349,157);rows(383,311)
