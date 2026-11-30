"""Fixed unit scalar low-head exclusions in the rank-eight two-head chart."""
from itertools import combinations
from math import prod
import sympy as s
X,x=s.symbols("X x")
J4,J5,J6=[s.expand(s.jacobi(j,0,1,2*X-1)) for j in (4,5,6)]
L5,L6=[s.expand(s.legendre(j,2*X-1)) for j in (5,6)]
assert all(p.subs(X,1)==1 for p in [J4,J5,J6,L5,L6,s.legendre(4,2*X-1)])
cases=[
 (J5-J4,37,[6,8,30,32],2,12,31),
 (L6-L5,1489,[84,327,475,1071,1294],3,20,755),
]
for parent,p,roots,deg,count,want in cases:
 Q,r=s.div(parent,X-1,X)
 f=s.Poly(Q,X)
 assert r==0 and f.degree()==len(roots) and f.LC()%p and len(set(roots))==len(roots)
 assert all(z not in (0,1) and f.eval(z)%p==0 for z in roots)
 products=[]
 for z in roots:
  for nodes in combinations([u for u in roots if u!=z],deg):
   G=s.Poly(X*s.prod(X-u for u in nodes),X)
   products.append(sum(int(c)*pow(z,j+1,p)*pow(j+1,-1,p) for (j,),c in G.terms())%p)
 assert len(products)==count and prod(products)%p==want
 print("fixed unit:",count,"oriented tests, product",want,"mod",p)
r=s.Rational
H=X**2-r(6,5)*x*X+r(3,10)*x*x
assert all(s.expand(s.integrate(X**d*H,(X,0,x)))==0 for d in (1,2))
js=[J4,J5,J6]
rr=[s.Poly(s.rem(f,H,X),X) for f in js]
M=s.Matrix([[f.subs(X,x) for f in js],[f.subs(X,1) for f in js],
            [q.nth(1) for q in rr],[q.nth(0) for q in rr]])
pr=lambda z:s.Poly(z,x).clear_denoms()[1].primitive()[1]
D=[pr(M[list(idx),:].det()) for idx in combinations(range(4),3)]
assert [f.degree() for f in D]==[10,11,14,10]
assert s.gcd(s.gcd(D[0],D[1]),s.gcd(D[2],D[3])).degree()==0
A,B=[s.Poly(D[j],x,modulus=17) for j in (0,2)]
assert (A.degree(),B.degree(),A.LC()%17,B.LC()%17)==(10,14,5,8)
assert A.resultant(B)%17==6
def p(c):return s.Poly(sum(r*x**i for i,r in enumerate(c)),x,modulus=17)
assert p([3,8,1,15,2,16,2,2,13,6,6,12,7])*A+p([10,4,15,15,9,13,9,10,2])*B==p([1])
print("anchored cubic endpoint: degree10/14 preserved, resultant6 mod17")
