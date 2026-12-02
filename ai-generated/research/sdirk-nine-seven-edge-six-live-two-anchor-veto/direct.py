"""Independent integer-only Sylvester eliminations, raw Laguerre construction, original quadrature."""
from math import comb,factorial
from itertools import combinations
from hashlib import sha256
def run(p,q):
 iv=lambda a:pow(a%p,-1,p);T=(7*q+2)%p;ev=lambda f,x:sum(c*pow(x,i,p)for i,c in enumerate(f))%p
 def lag(n,h):return sum(comb(n,j)*(-1)**(n-j)*pow(1+h,j,p)*iv(factorial(j))for j in range(n+1))%p
 r3=[x for x in range(p)if not lag(3,x)];r4=[x for x in range(p)if not lag(4,x)];uv=[x for x in range(p)if not (x*x-2*x-1)%p];assert len(r4)==4 and len(uv)==2 and not set(r3)&set(r4)
 hw=r4+[(j*q)%p for j in range(7)]+uv;assert len(set(hw+[7*q%p]))==14
 def det(y):
  a=[r[:]for r in y];s=1
  for j in range(len(a)):
   k=next((k for k in range(j,len(a))if a[k][j]%p),None)
   if k is None:return 0
   if k!=j:a[j],a[k]=a[k],a[j];s=-s
   s=s*a[j][j]%p;v=iv(a[j][j])
   for k in range(j+1,len(a)):
    t=a[k][j]*v%p;a[k]=[(b-t*c)%p for b,c in zip(a[k],a[j])]
  return s
 def times(cs,x):
  out=[0]*(len(cs)+1)
  for i,c in enumerate(cs):out[i]=(out[i]-x*c)%p;out[i+1]=(out[i+1]+c)%p
  return out
 def moment(a):return sum(c*sum(comb(i,j)*(-1)**(i-j)*pow(T,j,p)*iv(j+1)for j in range(i+1))for i,c in enumerate(a))%p
 R=[]
 for a,b in combinations(hw,2):
  base=times(times(times([1],7*q),a),b)
  M=[[moment([0]*(i+j)+base)for j in range(3)]for i in range(3)];y=[-moment([0]*(i+3)+base)%p for i in range(3)];d=det(M)
  C=[det([[y[i]if j==k else m for j,m in enumerate(row)]for i,row in enumerate(M)])*iv(d)%p for k in range(3)]+[1]
  F=times(times(times(C,7*q),a),b);assert len(F)==7 and all(not moment([0]*i+F)for i in range(3))
  J=[(-1)**j*sum(comb(i,j)*F[i]*pow(14*q-2,i-j,p)for i in range(j,7))%p for j in range(7)]
  S=[[0]*j+f+[0]*(5-j)for f in(F,J)for j in range(6)];v=det(S);assert v;R.append((a,b,d,v))
 print('literal prime',p,q,'integer 12x12 Sylvesters',len(R),'det/resultant SHA',sha256(repr(R).encode()).hexdigest())
if __name__=='__main__':run(1823,499);run(1847,1365)
