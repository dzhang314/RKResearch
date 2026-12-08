"""Exact live q4 origin-shared marker exclusion at the inherited degree-512 place.""" 
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from functools import reduce
def tr(a):
 a=[x%P for x in a]
 while len(a)>1 and not a[-1]:a.pop()
 return a
def add(a,b):return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(a,s):return tr([x*s for x in a])
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%P
 return tr(z)
def div(a,b):
 a=tr(a); q=[0]*max(1,len(a)-len(b)+1)
 while any(a) and len(a)>=len(b):
  k=a[-1]*pow(b[-1],-1,P)%P;d=len(a)-len(b);q[d]=k
  a=sub(a,[0]*d+sc(b,k))
 return tr(q),a
def ev(a,x):return reduce(lambda v,c:(v*x+c)%P,a[::-1],0)
def comp(a,b):return reduce(lambda v,c:add(mul(v,b),[c]),a[::-1],[0])
def invmod(a,b):
 x,y,s,u=b,a,[0],[1]
 while any(y):
  q,z=div(x,y); x,y,s,u=y,z,u,sub(s,mul(q,u))
 assert len(x)==1 and x[0]
 return div(sc(s,pow(x[0],-1,P)),b)[1]
def gcd(a,b):
 while any(b):a,b=b,div(a,b)[1]
 return sc(a,pow(a[-1],-1,P))
from math import factorial
P=109; z,r,t,x=30,10,61,99
B4=reduce(lambda f,j:mul(f,[-t*j,1]),[2,z,r,x],[1])
B=mul([0,1],B4)
m=lambda f,j:sum(a*factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,P) for i,a in enumerate(f))%P
def row(f):return [m(f,j)*pow(j,-1,P)%P for j in range(2,6)]
def det(M):
 a,b,c=M
 return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%P
def pl(A,B):
 p=lambda i,j:(A[i]*B[j]-A[j]*B[i])%P
 return det([[p(2,3),-p(1,3),p(1,2)],[-p(1,3),p(1,2)+p(0,3),-p(0,2)],[p(1,2),-p(0,2),p(0,1)]])
w=row(B)
minors=[(w[0]*w[2]-w[1]**2)%P,(w[0]*w[3]-w[1]*w[2])%P,(w[1]*w[3]-w[2]**2)%P]
print('B5 moments',w,'minors',minors)
assert minors==[15,93,54] and all(minors)
w2=[m(B,j+1)*pow(j,-1,P)%P for j in range(2,6)]
print('B6 line',w,w2,'det',pl(w,w2))
assert pl(w,w2)==15
# s_j(y)=m_j(X B4)-t*y*[m_j(B4)-B4(0)/42]
sv=lambda y,j:(m(B,j)-t*y*(m(B4,j)-B4[0]*pow(42,-1,P)))%P
d=lambda y: pl([sv(y,j)*pow(j,-1,P)%P for j in range(2,6)],[sv(y,j+1)*pow(j,-1,P)%P for j in range(2,6)])
# exact degree<=6 Lagrange interpolation at7 points
D=[0]
for i in range(7):
 pol=reduce(lambda f,j:mul(f,[-j,1]),[j for j in range(7) if j!=i],[1])
 D=add(D,sc(pol,d(i)*pow(ev(pol,i),-1,P)%P))
U=[40,91,46]
assert len(D)==7 and D[-1] and U[-1] and gcd(D,U)==[1]
assert D==[15,17,107,44,107,22,77]
print('B7 det',D,'gcd',gcd(D,U))
