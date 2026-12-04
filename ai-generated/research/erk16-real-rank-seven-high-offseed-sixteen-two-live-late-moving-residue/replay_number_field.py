
import sympy as S
from sympy.polys.domains import QQ
from sympy.polys.rings import ring
from itertools import permutations
z=S.symbols("z")
P=S.Poly(100*z**4-460*z**3+819*z**2-672*z+210,z,domain=QQ)
const=S.symbols("u")
L=(12*z-9)*const+10*z**2+8*z-12
M=(700*z**3-1848*z**2+1575*z-420)*const+600*z**4-700*z**3-1008*z**2+1680*z-560
assert S.expand(S.resultant(L,M,const)-2*z*P.as_expr())==0
assert P.is_irreducible
K=QQ.alg_field_from_poly(P,alias="z")
ze=K.unit
assert 100*ze**4-460*ze**3+819*ze**2-672*ze+210==K.zero
assert 12*ze-9!=K.zero
R,s=ring("s",K)
u=-(10*ze**2+8*ze-12)/(12*ze-9)
v=-K(6)*(u+1)/5; w=(K(3)*u/10)+K(2)/5
def mul(A,B):
    C=[R.zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C
def prod(seq):
    x=R.one
    for v in seq:x*=v
    return x
J=[w*s**3,v*s**2,u*s,R.one]
L=mul(mul(J,[-s,R.one]),[-ze*s,R.one])
A=[[sum((x*QQ(1,(i+j+k+2)*(i+j+k+3)) for k,x in enumerate(L)),R.zero) for j in range(4)] for i in range(6)]
def det(rows):
    B=[A[i] for i in rows]
    return sum(((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*prod(B[i][p[i]] for i in range(4)) for p in permutations(range(4))),R.zero)
a=det([0,1,2,3]);b=det([0,1,2,4]);g=a.gcd(b)
assert a.degree()==b.degree()==20 and g==R.one
print("degrees",a.degree(),b.degree(),"gcd",g.degree())
