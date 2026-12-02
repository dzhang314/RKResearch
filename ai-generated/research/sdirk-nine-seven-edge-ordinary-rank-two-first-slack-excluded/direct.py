"""Direct original-row and integration control at two complete chosen split places.
No imported primary modulus/partner polynomial or matrix elimination."""
from math import comb,factorial
from itertools import permutations
def det(A,p):
 a=[list(r)for r in A];s=1;n=len(a)
 for j in range(n):
  i=next((i for i in range(j,n)if a[i][j]%p),None)
  if i is None:return 0
  if i!=j:a[i],a[j]=a[j],a[i];s=-s
  v=a[j][j]%p;s=s*v%p
  for i in range(j+1,n):
   z=a[i][j]*pow(v,-1,p)%p;a[i]=[(a[i][k]-z*a[j][k])%p for k in range(n)]
 return s%p
def matvec(A,v,p):return [sum(x*y for x,y in zip(row,v))%p for row in A]
def diff(a,b,p):return [(x-y)%p for x,y in zip(a,b)]
def source(p,q):
 rec=lambda z:pow(z%p,-1,p);T=(7*q+2)%p;u=(2-q)%p
 def moment(j,m): # genuine four / eight applications of normalized J-I to h^m; integrate to T
  a=[comb(m,i)*(-1)**(m-i)%p for i in range(m+1)]
  for _ in range(j):a=[(x-y)%p for x,y in zip([0]+[v*rec(i+1)%p for i,v in enumerate(a)],a+[0])]
  return sum(z*pow(T,i,p)*rec(i+1)for i,z in enumerate(a))%p
 assert moment(8,0)==0 and moment(7,0)!=0
 def taps(s,x,a,b):
  return [[1,0,0,0,0],[q,1,0,0,0],[u,0,1,0,0],[2*q-s,s,0,1,0],[(x-a-b)%p,a,b,0,1]]
 def reads(A):
  c=matvec(A,[1]*5,p);h=[(x-1)%p for x in c];d=diff(matvec(A,c,p),[x*x*rec(2)for x in c],p);nd=diff(matvec(A,d,p),d,p)
  beta=2*d[1]%p;W=diff([x*y for x,y in zip(h,d)],[beta*x for x in nd],p)
  return h,d,W
 y0=reads(taps(0,0,0,0))[2][3];y1=reads(taps(1,0,0,0))[2][3];assert (y1-y0)%p
 s=-y0*rec(y1-y0)%p;_,base,res=reads(taps(s,0,0,0));assert not any(res[:4]);delta=base[3]
 def partner(x):
  k=(x*rec(2))%p;Y=(delta-(1+2*x-x*x)*rec(2))%p
  a=Y*(u-k)*rec(q)*rec(u-q)%p;b=Y*(k-q)*rec(u)*rec(u-q)%p
  A=taps(s,x,a,b);h,d,err=reads(A);assert d[-1]==delta
  return h,d,err[-1]
 ys=[partner(x)[2]for x in range(4)]
 def inc(v):return [(b-a)%p for a,b in zip(v,v[1:])]
 assert inc(inc(inc(ys)))[0]%p # original upper degree 3, leading unit here
 roots=[x for x in range(p)if partner(x)[2]==0];assert len(roots)==3 and 2*q%p in roots
 print('proof place',p,'q',q,'physical on2 tap',s,'raw cubic roots',roots)
 outs=[]
 for z in roots:
  if z==2*q%p:continue
  h,d,err=partner(z);assert not err;hs=h+[3*q%p]
  A=[[pow(x,i,p)for x in hs]+[0]for i in range(5)]
  A+=[[(x**i*v)%p for x,v in zip(h,d)]+[0,pow(hs[-1],i,p)]for i in range(3)]
  rhs=[moment(4,i)for i in range(5)]+[0]*3
  m=A[:7];dt=det(m,p);assert dt
  nums=[det([[rhs[i]if j==k else a for j,a in enumerate(row)]for i,row in enumerate(m)],p)for k in range(7)];w=[x*rec(dt)%p for x in nums]
  assert matvec(A,w,p)==rhs
  r=(w[6]**2+w[5]*sum(b*x*x for b,x in zip(w,d)))%p;assert r
  print('partner',z,'det7',dt,'readings',w,'cleared discarded square times det7^2',r*dt*dt%p,'normalized',r);outs.append((p,q,z,h,d,hs,A,rhs,dt,w,r))
 return outs
if __name__=='__main__':
 for p,q in [(1009,277),(1021,499)]:source(p,q)
