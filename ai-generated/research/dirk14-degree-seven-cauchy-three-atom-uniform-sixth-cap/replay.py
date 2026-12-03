from itertools import combinations
import sympy as S
from flint import arb,ctx
ctx.dps=75
T,a,b,c,l,m=S.symbols("T a b c l m")
C=T**3-a*T**2+b*T-c
En=lambda F,j:S.Add(*(cc*T**ii[0]/(ii[0]+j) for ii,cc in S.Poly(F,T).terms()))
P=60*(T*En(C,2)-(l+m*T)*C)
rem=lambda f:S.rem(f,P,T)
K=[rem(C*T**i)for i in range(3)]
def det(end):
    return S.factor(S.Matrix([[S.Poly(A,T).nth(i)for i in range(4)]
                              for A in K+[rem(end)]]).det())
D=9*a*a*c-a*b*b-18*b*c
assert S.cancel(det(T*T*En(C,3))-c*c*D/(864*(5*m-1)**2))==0
assert S.cancel(det(T*En(P,2))+5*c*c*(m+1)*D/(72*(5*m-1)**2))==0
print("Exact quartic remainders for M(XG) and D5 share the stated obstruction.")

J=S.Poly(S.jacobi(6,1,1,2*T-1),T).monic()
L=[(".06412992574",".06412992575"),(".20414990928",".20414990929"),
   (".39535039104",".39535039106"),(".60464960894",".60464960896"),
   (".79585009071",".79585009073"),(".93587007425",".93587007426")]
Q=S.Rational
def B(s):
    q=Q(s)
    return arb(int(q.p))/int(q.q)
roots=[]
for lo,hi in L:
    assert J.count_roots(Q(lo),Q(hi))==1
    roots.append(B((Q(hi)+Q(lo))/2)+arb(0,B((Q(hi)-Q(lo))/2).upper()))
assert len(roots)==6 and all(a<b for a,b in zip(roots,roots[1:]))
guard=0
for x,y,z in combinations(roots,3):
    a=x+y+z
    b=x*y+x*z+y*z
    c=x*y*z
    assert c>0 and abs(9*a*a*c-a*b*b-18*b*c).lower()>B(".0000082")
    guard+=1
assert guard==20
print("All 20 real missing Jacobi triples have a strict nonzero common numerator.")
