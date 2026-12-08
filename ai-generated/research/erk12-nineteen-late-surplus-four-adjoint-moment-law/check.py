"""Exact q4 reflected moment law and inherited rational-ratio field checks.""" 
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
import ast
from pathlib import Path
from fractions import Fraction
from math import factorial
s=(Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-nodal-moment-obstruction'/'check.py').read_text()
data=next(ast.literal_eval(n.value) for n in ast.parse(s).body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='CASES' for x in n.targets))
assert len(data)==21
assert {Fraction(z) for z,_,_ in data}=={Fraction(a,b) for a in range(-4,5) for b in range(1,5) if __import__('math').gcd(a,b)==1 and Fraction(a,b) not in (0,1,2)}|{Fraction(5,3)}
for ztxt,dd,R in data:
 P,z,r,t,x,e,y,k =R[:8]
 F=[0,-1,20,-120,300,-330,132]
 known=[j*t%P for j in [0,2,z,r,x,y,k]]
 assert t%P and len(set(known))==7
 E=reduce(lambda f,j:mul(f,[-j,1]),known,[1])
 root=t*e%P
 assert ev(E,root) and ev(F,root)
 A,rem=div(sub(F,sc(E,ev(F,root)*pow(ev(E,root),-1,P)%P)),[-root,1]);assert rem==[0] and len(A)<=7 and A[0]==0
 mom=lambda j:sum(a*factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,P) for i,a in enumerate(A))%P
 m=[mom(j)*pow(j,-1,P)%P for j in range(2,6)]
 tests=[(m[0]*m[2]-m[1]**2)%P,(m[0]*m[3]-m[1]*m[2])%P,(m[1]*m[3]-m[2]**2)%P]
 print(ztxt,P,m,tests)
 assert all(tests)
