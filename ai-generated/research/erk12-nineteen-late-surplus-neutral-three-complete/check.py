"""Symbolic fourth-primitive reconstruction, then exhaustive fixed triples."""
from itertools import permutations
from math import prod
import sympy as s

X,a,b,t = s.symbols("X a b t")
B,g = s.symbols("B g")
frac=s.Rational
eq=lambda x,y:s.cancel(x-y)==0
gamma=lambda x:x**2*(x-2)/4
U=X**2*(X-2)**2/4
JT=X**3/3-X**2
assert eq(JT-(X-1)*U,-X**3*(3*X**2-15*X+20)/12)
assert s.discriminant(3*X**2-15*X+20,X)==-15
S2=(B-g)/3
S1=2*B+2*g-2*S2
assert eq(S1+4*S2,8*B/3+4*g/3)
assert eq(S1+16*S2,frac(20,3)*B-frac(8,3)*g)
k=frac(20,3)-frac(32,5)
assert k==frac(4,15)
S1=a**2*(a-1)/3
S2=a**2*(a-1)/12
assert eq(S1+2*S2,a**2/2+2*gamma(a))
assert eq(S1+4*S2,a**3/3+4*gamma(a)/3)
assert eq(S1+16*S2,5*a**2*(a-1)/3)
Sa=s.factor((S1+16*S2-a**5/5)/gamma(a))
assert eq(Sa,-4*(3*a**3-25*a+25)/(15*(a-2)))
S=s.interpolate([(1,frac(4,5)),(2,-frac(8,3)),(a,Sa)],X)
for node,target in [(1,frac(4,5)),(2,-frac(8,3)),(a,Sa)]:
    assert eq(S.subs(X,node),target)
H=X*(X-1)*(X-2)*(X-a)
coeff=s.Poly(H,X)
err=2*coeff.nth(1)+frac(4,3)*coeff.nth(2)+(2-X)*coeff.nth(3)+S*coeff.nth(4)
gate=s.factor((s.integrate(H,(X,0,X))+gamma(X)*err).subs(X,b))
assert eq(gate,b**2*(a-b)*(b-1)*(2*a*b-5*a-5*b+12)/(15*(a-2)**2))
print("quartic primitive:",gate)
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
for p,expected in ((181,133),(479,44),(491,125)):
    assert s.isprime(p) and 132%p
    roots=[i for i in range(p) if int(D.subs(X,i))%p==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots
    values=[(2*A*B-5*T*A-5*T*B+12*T*T)%p for T,A,B in permutations(roots,3)]
    assert len(values)==60 and all(values) and prod(values)%p==expected
    print(p,roots,"60 nonzero fixed triples; product",expected)
