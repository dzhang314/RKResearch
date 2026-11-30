"""Exact quartic-head d2 and three-quiet-live cubic receipts (ERK12 width 19)."""
from itertools import combinations
from math import prod
import sympy as s

X,x,Y=s.symbols("X x Y")
R=s.Rational
def primitive(p):
    return s.Poly(p,x).clear_denoms()[1].primitive()[1]
def cs(f,p):
    return [int(z)%p for z in reversed(f.all_coeffs())]
def poly(cs,p):
    return s.Poly(sum(c*x**i for i,c in enumerate(cs)),x,modulus=p)

L5,L6=[s.Poly(s.legendre(j,2*X-1),X).as_expr() for j in (5,6)]
J4,J5,J6=[s.Poly(s.jacobi(j,0,1,2*X-1),X).as_expr() for j in (4,5,6)]
assert s.gcd(L5,L6)==1 and s.gcd(J5,J6)==1
assert J4==126*X**4-280*X**3+210*X*X-60*X+5

def intmod(p,y,roots):
    f=s.Poly(s.prod(X-u for u in roots),X)
    return sum(int(c)*(1-pow(y,j+1,p))*pow(j+1,-1,p) for (j,),c in f.terms())%p
p=2267
roots5=[412,790,1234,1300,1419]
assert s.Poly(J5,X).LC()%p and len(set(roots5))==5 and all(a and J5.subs(X,a)%p==0 for a in roots5)
v0=[intmod(p,y,(0,u)) for y in roots5 for u in roots5 if u!=y]
v1=[intmod(p,y,uv) for y in roots5 for uv in combinations([u for u in roots5 if u!=y],2)]
assert (len(v0),prod(v0)%p,len(v1),prod(v1)%p)==(20,2033,30,748)

p=193
roots6=[37,47,51,143,147,157]
assert s.Poly(L6,X).LC()%p and len(set(roots6))==6 and all(a and L6.subs(X,a)%p==0 for a in roots6)
v2=[intmod(p,y,uvw) for y in roots6 for uvw in combinations([u for u in roots6 if u!=y],3)]
assert len(v2)==60 and prod(v2)%p==13
print("fixed upper products: 2033/748 mod 2267 and 13 mod 193")

G=X**2-R(6,5)*x*X+R(3,10)*x*x
assert all(s.expand(s.integrate(X**j*G,(X,0,x)))==0 for j in (1,2))
T,r=s.div(L5.subs(X,x)*L6-L6.subs(X,x)*L5,X-x,X)
assert r==0
_,r=s.div(T,G,X)
V=[primitive(c) for c in s.Poly(r,X).all_coeffs()]
assert [f.degree() for f in V]==[9,10] and s.gcd(*V).degree()==0
p=13
a,b=[s.Poly(f,x,modulus=p) for f in V]
assert (a.degree(),b.degree(),a.LC()%p,b.LC()%p)==(9,10,8,4)
assert a.resultant(b)%p==11
assert poly([9,1,7,11,10,4,11,9,12],p)*a+poly([2,12,5,1,4,10,2,2],p)*b==poly([1],p)
print("unweighted omitted-root remainders: degree 9/10 preserved and resultant 11 mod 13")

Js=[J4,J5,J6]
rs=[s.Poly(s.rem(j,G,X),X) for j in Js]
M=s.Matrix([[j.subs(X,x) for j in Js],[r.nth(1) for r in rs],[r.nth(0) for r in rs]])
d=s.cancel(M.det()/x**2)
A=primitive(d)
assert A.degree()==12 and A.eval(0)!=0
c=M.row(0).cross(M.row(1))
H=primitive(c[2])
assert H.degree()==8 and s.gcd(A,H).degree()==0
P=sum(v*j for v,j in zip(c,Js))
T,r=s.div(P,X-x,X)
assert r==0
Q,r=s.div(T,G,X)
assert s.degree(Q,X)==3
assert all(s.rem(z,A.as_expr(),x)==0 for z in s.Poly(r,X).all_coeffs())
U=s.integrate(G,(X,Y,1)).subs(Y,X).expand()
assert s.degree(U,X)==3 and U.subs(X,1)==0
B=primitive(s.resultant(Q,U,X))
assert B.degree()==33 and s.gcd(A,B).degree()==0
p=19
Ap,Hp,Bp=[s.Poly(f,x,modulus=p) for f in (A,H,B)]
assert (Ap.degree(),Hp.degree(),Bp.degree())==(12,8,33)
assert (Ap.LC()%p,Hp.LC()%p,Bp.LC()%p)==(10,4,18)
assert Hp.degree()==8 and Ap.resultant(Hp)%p==7
assert Bp.degree()==33 and Ap.resultant(Bp)%p==16
z=Bp.rem(Ap)
assert cs(z,p)==[4,4,14,6,16,1,6,13,4,3,3,12]
assert poly([5,13,4,17,3,18,8,7,5,0,1,15],p)*Hp+poly([14,8,4,1,11,12,18,13],p)*Ap==poly([1],p)
assert poly([6,4,7,7,3,6,4,17,17,2,0,8],p)*z+poly([16,16,13,8,9,15,2,0,11,10,17],p)*Ap==poly([1],p)
print("weighted Jacobi D12: minor deg 8 resultant 7 and full upper deg 33 resultant 16 mod 19")
