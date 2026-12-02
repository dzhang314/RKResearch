"""Independent stdlib: scalar measures on two split fields from exact formal quadrature."""
from fractions import Fraction as F
from math import comb
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def test(p,q):
 inv=lambda s:pow(s%p,-1,p);T=(7*q+2)%p
 hor=lambda a,x:sum(v*pow(x,k,p)for k,v in enumerate(a))%p
 assert not hor(D,q)and hor([j*x for j,x in enumerate(D)][1:],q)
 def mul(f,a):
  g=[0]*(len(f)+1)
  for j,x in enumerate(f):g[j]=(g[j]-a*x)%p;g[j+1]=(g[j+1]+x)%p
  return g
 def read(P):
  # Fubini is not needed: direct average primitive from shifted variable -1 to T-1.
  return sum(a*(pow(T-1,i+1,p)-(-1)**(i+1))*inv((i+1)*T)for i,a in enumerate(P))%p
 fixed=[6*q%p,(8*q-2)%p,7*q%p];F0=[1]
 for h in fixed:F0=mul(F0,h)
 mom=[read([0]*j+F0)for j in range(6)];A=[mom[j:j+3]+[-mom[3+j]%p]for j in range(3)]
 det=1
 for j in range(3):
  k=next(k for k in range(j,3)if A[k][j]);det=det*A[k][j]*(1 if k==j else -1)%p;A[k],A[j]=A[j],A[k];s=inv(A[j][j]);A[j]=[v*s%p for v in A[j]]
  for k in range(3):
   if k!=j:
    s=A[k][j];A[k]=[(v-s*x)%p for v,x in zip(A[k],A[j])]
 C=[r[-1]for r in A]+[1];N=C[:]
 for h in fixed:N=mul(N,h)
 uv=[u for u in range(p)if not (u*u-2*u-1)%p];assert len(uv)==2
 pts=[0,*uv,2*q%p,3*q%p,4*q%p,5*q%p];guards=[hor(N,h)for h in pts];assert all(guards)and all(not hor(N,v)for v in fixed)and all(not read([0]*j+N)for j in range(3))
 print('literal place',p,q,'fixed trio',fixed,'moment det',det,'companion',C,'seven occupied guards',guards)
 return p,N,pts,guards,fixed
if __name__=='__main__':test(383,311);test(1151,37)
