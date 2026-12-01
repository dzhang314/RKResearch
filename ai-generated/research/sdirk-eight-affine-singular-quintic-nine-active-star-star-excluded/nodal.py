from original import models,uni,cfs
from flint import fmpq_poly,fmpq
from itertools import permutations
def nodal(lab,F,items):
 x,z,td,tn,kn,ln,T,det,P,TT,Q,A5,nn,dd,ee,ff=items
 Qall,Q5=cfs(Q),cfs(A5)
 R=fmpq_poly
 cv=lambda a:uni(a)%F
 sg=lambda a:cv(a)
 x,z,td,tn,kn,ln,nn,dd,ee,ff=map(sg,(x,z,td,tn,kn,ln,nn,dd,ee,ff));g=R([0,1])%F;one=R([1]);zero=R([]);lg=R([1,-20,90,-140,70]);L=lambda a:((((a*70-140)*a+90)*a-20)*a+1)%F
 ring=lambda a:a%F
 def trim(a):
  while a and a[-1].is_zero():a.pop()
  return a
 def ped(a,b):
  a=a[:];assert b
  while len(a)>=len(b):
   d=len(a)-len(b);c=a[-1]
   a=trim([ring(u*b[-1]-(b[i-d]*c if 0<=i-d<len(b) else zero)) for i,u in enumerate(a)])
  return a
 A=[sg(a) for a in Qall];B=[sg(a) for a in Q5]
 if lab=='cubic':
  assert not any(t.is_zero() for t in (A[3],dd,ff))
  # Verify the actual third cubic factor in the original number field.
  assert ring(sum((t*nn**i*dd**(3-i) for i,t in enumerate(A)),zero)).is_zero()
  E=[ring(g*g*(A[1]*dd*ff-A[3]*nn*ee)),ring(-g*A[3]*dd*ee),ring(A[3]*dd*ff)]
 else:
  A,B=trim(A),trim(B);assert len(A)==4
  seq=[]
  while B:A,B=B,ped(A,B);seq.append(len(A)-1)
  assert len(A)==2 and not A[1].is_zero()
  n,d=-A[0],A[1]
  E=[ring(g*g*n*(3*n-d)),ring(-g*d*(5*n-d)),ring(2*d*d)]
 def add(a,b):return [ring((a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero)) for i in range(max(len(a),len(b)))]
 def mul(a,b):
  c=[zero]*(len(a)+len(b)-1)
  for i,t in enumerate(a):
   for j,v in enumerate(b):c[i+j]=ring(c[i+j]+t*v)
  return c
 def rem(a):
  a=a[:]
  while len(a)>4:
   c=a.pop()/70;off=len(a)-4
   for i in range(4):a[i+off]=ring(a[i+off]-c*lg[i])
  return a+[zero]*(4-len(a))
 W=[sum((lg[m]*fmpq(1,m-i) for m in range(i+1,5)),fmpq(0)) for i in range(4)]
 G=[one]
 for h in ([2*g*g,-4*g,one],E,[-x,one],[ring(td*z*z-g*g*tn),ring(-2*z*td),td]):G=rem(mul(G,h))
 first=rem(mul(G,[R([a]) for a in W]));sec=rem([zero,*first]);th=rem([zero,*sec]);TV=[ring(kn*L(x)-ln*x),ln]
 cols=[first,sec,th,rem(mul(TV,TV))];acc=zero
 for p in permutations(range(4)):
  acc2=one
  for i in range(4):acc2=ring(acc2*cols[i][p[i]])
  acc=ring(acc+(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*acc2)
 assert not acc.is_zero() and acc.gcd(F).degree()==0
 print(lab,'exact base',F.degree(),'null-cone determinant reduced degree',acc.degree(),'gcd with genuine diagonal one',flush=True)
 assert acc.degree()==F.degree()-1
 return acc
if __name__=='__main__':
 for lab,raw,f,z in models():nodal(lab,f,z)
