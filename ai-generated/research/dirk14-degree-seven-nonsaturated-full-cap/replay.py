"""Clock-lift, virtual pivot, and localized reverse arithmetic."""
from itertools import combinations
from math import prod
from sympy import Matrix, Poly, Rational as Q, cancel, symbols

# A virtual support at 1,3,5 is represented by its last physical pivot.
n=11
O=Q(0)
unit=lambda i:Matrix([[int(j==i)for j in range(n)]])
alpha=2*unit(1)-3*unit(3)+2*unit(5)
assert sum(alpha)==1
test=[unit(0),unit(2),unit(4),alpha,unit(7),unit(10)]
pivot=[0,2,4,5,7,10]
E=Matrix.vstack(*test)
section=Matrix.hstack(*[unit(i).T/u[i]for i,u in zip(pivot,test)])
assert E*section==Matrix.eye(6)
A=Matrix([[Q((5*i+7*j+1)%13-6,7)if j<=i else O for j in range(n)] for i in range(n)])
T=E*A*section
assert all(T[i,j]==0 for i in range(6)for j in range(i+1,6))
print("Signed virtual evaluations preserve the six-copy causal argument via the last physical support pivot.")

t=symbols("t")
old=[Q(1),Q(1,3),Q(2,5),Q(-1,7),Q(11,12),Q(7,13)]
B=prod(t-a for a in old)
assert all(Poly(B*t**k,t).degree()==6+k for k in range(5))
new=[old[-1]]+[Q(i,37)for i in range(1,9)]
assert B.subs(t,new[0])==0 and all(B.subs(t,x)!=0 for x in new[1:])
for d in (3,4):
    for ss in combinations(new[1:],d+1):
        assert Matrix([[B.subs(t,s)*s**j for s in ss]for j in range(d+1)]).det()!=0
print("Actual shared site removed: B6 P3/P4 require at least five/six off support; they do not kill the shared coordinate itself.")

r=symbols("r")
s=Q(1)
A0,A1,A2=Matrix([[1,1,1],[0,1,r],[0,1,r*r]]).inv()*Matrix([r,r*r/2,r**3/3])
G=A1/6
assert cancel(G-r**3/(36*(r-1)))==0
assert cancel((A1+A2*r**3-r**4/4)/G-3*(r-1)*(r-2))==0
print("At the first off receiver after 0,1, true C3 fixes the live h-column and the actual cubic mark coefficient.")
