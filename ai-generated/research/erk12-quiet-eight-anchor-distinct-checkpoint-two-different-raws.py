"""Quiet eight/three, distinct checkpoint, two different actual raw clocks at 11/12."""
from functools import reduce
from itertools import combinations

from sympy import Matrix, Poly, Rational, resultant, symbols

Y,a,m=symbols("Y a m")
H2=2*(2-m)*Y**2-3*a*Y+a*a*m
S=Poly((Y-a)*H2*((6-5*m)*Y-a*(7-6*m)),Y)
B=Matrix(4,3,lambda i,j:sum(
    27720*Rational(1,(k+i+j+2)*(k+i+j+3))*S.nth(k) for k in range(5)))
assert all(Poly(q,a,m).domain.is_ZZ for q in B)
C=[Poly(B[list(I),:].det(method="domain-ge"),a,m).primitive()[1].as_expr()
   for I in combinations(range(4),3)]
assert [Poly(q,a,m).degree_list() for q in C]==[(12,6)]*4
R=[Poly(resultant(C[0],q,a),m) for q in C[1:]]
assert [r.degree() for r in R]==[144]*3
F=reduce(Poly.gcd,R).primitive()[1].exquo(
    Poly((m*(m-2)*(5*m-6)*(6*m-7))**9,m)).primitive()[1]
assert F.degree()==72 and F.is_irreducible
assert Poly(Poly(C[0],a).LC()+116424*m**3*(6*m-7)**3,m).is_zero

p=113
assert int(F.LC())%p==89
assert int(F.eval(42))%p==0
assert (42*(42-2)*(5*42-6)*(6*42-7)*116424)%p!=0
G=reduce(Poly.gcd,[Poly(q.subs(m,42),a,modulus=p) for q in C])
assert G.as_expr()==a+20
V=B.subs({m:42,a:-20}).applyfunc(lambda x:int(x)%p)
Q=[int(x)%p for x in V[0,:].cross(V[1,:])]
assert Q[2]!=0
def entry(i,j):
    if j==3:return ((i+2)*(i+3)*(-20)**i)%p
    return int(sum(27720*Rational(1,(i+j+k+4)*(i+j+k+5))*Q[k]
                   for k in range(3)))%p
d=int(Matrix(4,4,entry).det())%p
assert d
print("quiet eight/three distinct checkpoint two different raws",p,F.degree(),42,-20,Q,d)
