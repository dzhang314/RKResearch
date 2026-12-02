"""Independent original-clock pairing, exact scalar moments, literal 12x12 and 10x10 Sylvesters."""
from math import comb,factorial
from itertools import product
from hashlib import sha256
def run(p,q):
 T=(7*q+2)%p;s=(14*q-2)%p;inv=lambda a:pow(a%p,-1,p)
 ev=lambda a,x:sum(t*pow(x,i,p)for i,t in enumerate(a))%p
 def raw_lag(j,h):
  return sum((-1)**(j-k)*comb(j,k)*pow(1+h,k,p)*inv(factorial(k))for k in range(j+1))%p
 zset=[h for h in range(p)if raw_lag(3,h)==0];ws=[h for h in range(p)if (1+2*h-h*h)%p==0]+[j*q%p for j in range(2,6)]
 sink=7*q%p;assert len(set(zset+ws+[sink]))==10 and len(zset)==3 and len(ws)==6
 def det(a):
  A=[r[:]for r in a];sign=1;v=1
  for i in range(len(A)):
   k=next((k for k in range(i,len(A))if A[k][i]%p),None)
   if k is None:return 0
   if k!=i:A[i],A[k]=A[k],A[i];sign=-sign
   pivot=A[i][i];v=v*pivot%p
   for k in range(i+1,len(A)):
    b=A[k][i]*inv(pivot)%p;A[k]=[(r-b*t)%p for r,t in zip(A[k],A[i])]
  return sign*v%p
 def mark(a,x):
  out=[0]*(len(a)+1)
  for j,t in enumerate(a):out[j+1]+=t;out[j]-=x*t
  return [b%p for b in out]
 def moment(f):
  return sum(t*sum(comb(i,j)*(-1)**(i-j)*pow(T,j,p)*inv(j+1)for j in range(i+1))for i,t in enumerate(f))%p
 def refl(a):return [(-1)**k*sum(comb(i,k)*a[i]*pow(s,i-k,p)for i in range(k,len(a)))%p for k in range(len(a))]
 def res(a):
  n=len(a)-1;b=refl(a);assert len(b)==n+1 and a[-1] and b[-1]
  S=[[0]*j+list(reversed(f))+[0]*(n-1-j)for f in (a,b)for j in range(n)]
  r=det(S);assert r;return r
 sext=[];quin=[]
 for w,z in product(ws,zset):
  base=mark(mark(mark([1],w),z),sink)
  H=[[moment([0]*(i+j)+base)for j in range(3)]for i in range(3)]
  y=[-moment([0]*(i+3)+base)%p for i in range(3)];dt=det(H);assert dt
  C=[det([[y[i]if k==j else t for k,t in enumerate(row)]for i,row in enumerate(H)])*inv(dt)%p for j in range(3)]+[1]
  a=mark(mark(mark(C,z),w),sink);assert all(not moment([0]*j+a)for j in range(3));sext.append((w,z,dt,res(a)))
 # P_(n+1)(2x-1) = ((2n+1)(2x-1)P_n-nP_(n-1))/(n+1), x=(1+h)/T.
 a=[1];b=[(2*inv(T)-1)%p,2*inv(T)%p];s0,s1=b
 for j in range(1,5):
  c=[0]*(len(b)+1)
  for i,t in enumerate(b):c[i]+=(2*j+1)*s0*t;c[i+1]+=(2*j+1)*s1*t
  for i,t in enumerate(a):c[i]-=j*t
  a,b=b,[t*inv(j+1)%p for t in c]
 def anchor(w):
  f,g=ev(a,w),ev(b,w);assert f
  out=[(f*t-(a[i]if i<len(a)else 0)*g)%p for i,t in enumerate(b)]
  assert len(out)==6 and out[-1] and not ev(out,w);return out
 V=anchor(sink)
 for w in ws:
  v=ev(V,w);assert v;quin.append((w,v,ev(a,w),res(anchor(w))))
 print('literal prime',p,q,'12x12 Sylvesters',len(sext),sha256(repr(sext).encode()).hexdigest(),'10x10 Sylvesters',len(quin),sha256(repr(quin).encode()).hexdigest())
if __name__=='__main__':run(263,108);run(457,314)
