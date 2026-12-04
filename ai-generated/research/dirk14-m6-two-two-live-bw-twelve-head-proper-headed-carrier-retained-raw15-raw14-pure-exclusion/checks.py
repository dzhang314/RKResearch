"""Raw15 immediate pure row: a fixed quadratic-field factor identity."""
import sympy as s
from sys import argv
direct=argv[1:]==['direct']
assert direct or argv[1:]==['fast']
a,T=s.symbols("a T")
q=a*a-4*a+1;m=(a-2)*(2*a-1)
Y=-a*(a+1)/q
phi=lambda X:(6*(1-a)**2*X-a*(a+1))/(5*m)
assert s.cancel(phi(Y)-Y-3*a*(a+1)*(a*a-3*a+1)/(5*m*q))==0
F=s.QQ.alg_field_from_poly(s.Poly(a*a-3*a+1,a),alias="a")
x=F.unit;one=F.one;zero=F.zero
q=x*x-4*x+1;m=(x-2)*(2*x-1)
y=-x*(x+1)/q
k=6*(1-x)**2/(5*m)
assert y==1+x and k==F.convert(6)/5 and (4-2*x)
def p(cs):return s.Poly.from_dict({(j,):c for j,c in enumerate(cs)},T,domain=F)
def hull(xs):
    a=p([one])
    for u in xs:a*=p([-u,one])
    return a
X=p([zero,one]);p3=hull((zero,one,x));p4=hull((zero,one,x,y))
def I(f):
    return s.Poly.from_dict({(j+1,):c/(j+1) for (j,),c in f.rep.to_dict().items()},T,domain=F)
def ev(f,t):
    a=zero
    for b in f.rep.to_list():a=a*t+b
    return a
L,J,K=I(p3),I(p4),I(X*p4)
assert not ev(J,y) and not ev(K,y)
nodes=(one,x,y)
v=(ev(K,one)/ev(L,one),ev(K,x)/ev(L,x),zero)
psi=p([zero])
for j,(a,b) in enumerate(zip(nodes,v)):
    if direct:
        h=hull(nodes[:j])
        psi+=h.mul_ground((b-ev(psi,a))/ev(h,a))
    else:
        h=hull(nodes[:j]+nodes[j+1:])
        psi+=h.mul_ground(b/ev(h,a))
assert not ev(psi,y)
alpha=hull((y,)).mul_ground(k)
c=ev(L,one)*k*(4-2*x)/((y-one)*(y-x))
assert c
assert alpha*K-psi*J==hull((zero,zero,one,x,y,y,y)).mul_ground(c)
print("Exact original golden field: both Ip4(y) and I(Xp4)(y) vanish, hence the paid carrier calibration has psi(y)=0.")
print("The true fourth residual factors as a nonzero constant times X^2(X-1)(X-x)(X-y)^3; an actual new fourth is impossible.")
