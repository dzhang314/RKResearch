"""Exact forward rank and terminal functional identities for the 8+5+8−1 splice."""
from pathlib import Path
import sys
from sympy import expand, factor, gcd, integrate, Rational, Symbol, Poly, binomial
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'erk12-twenty-seven-lobatto-eight-forward-exit'))
from forward import *
validate()
d=u
t6=trees(6)
small8=[rho(t)for t in trees(8)if all(sz(c)<=5 for c in t)]
assert len(trees(8))==115 and len(small8)==47
aug=[p(f,8)for f in s6+s7]+small8
ids=(0,2,11,20,31,48,59)
M=mat([aug[j] for j in ids]).extract(range(7),range(1,8))
P=lambda x:24*x**3-55*x**2+40*x-10
Qx=lambda x:48*x**3-123*x**2+100*x-29
assert factor(K.to_sympy(M.det())+17*d*P(d)/(1119744000*(2*d-1)))==0
L=[S(Poly.from_list(row[::-1],d).as_expr())for row in NULL_BITS]
b=[S(6),S(72)*(2*z-1),S(120)]
chosen=[0,2,11]
U=[factor(K.to_sympy(a*dot(L,rho((t6[i],))[1:])))for a,i in zip(b,chosen)]
Le=[d*(d*d+3*d-3),-d*(2*d-1)*(44*d*d-89*d+38),-20*d*(d*d+3*d-3)]
assert all(expand(e-q)==0 for e,q in zip(U,Le))
assert gcd(Le[0],Le[1])==d
x=Symbol('x')
B=[sum(c*x**i*d**j for i,row in enumerate(bits,1)for j,c in enumerate(row))for bits in GEN_BITS]
Hs=[integrate(f,(x,0,x))for f in B]
assert expand(Hs[2]+20*Hs[0]-x**2*(x-d)*P(x))==0
minor=Hs[0]*Le[1]-Hs[1]*Le[0]
assert expand(minor.subs(d,x)-x**4*P(x)*Qx(x)/60)==0
# Direct Bernstein coefficients on the two half intervals, all strictly negative.
left=[Rational(-29),Rational(-37,3),Rational(-71,12),Rational(-15,4)]
right=[Rational(-15,4),Rational(-19,12),Rational(-11,3),Rational(-4)]
def bern(cs):return sum(a*binomial(3,i)*x**i*(1-x)**(3-i)for i,a in enumerate(cs))
assert all(v<0 for v in left+right)
assert expand(bern(left)-Qx(x/2))==0
assert expand(bern(right)-Qx((1+x)/2))==0
assert Poly(P(x),x).count_roots()==1
assert Poly(Qx(x),x).count_roots()==1
assert P(Rational(1175,1000))<0<P(Rational(1176,1000))
assert Qx(Rational(27,20))<0<Qx(Rational(34,25))
# Fifth reverse row on a nominal-zero word and a separate degree-two direction.
r,y=Symbol('r'),Symbol('y')
kap=r*r*(3-2*r)
p_r=y*(2*r+(1-2*r)*y)
assert expand(p_r.subs(y,r)-kap)==0
assert expand(kap/4+r*r*(r-1)-r**4/4+r*r*(1-r)**2/4)==0
q=y*(y-1)*(y-r)
assert expand(integrate(q,(y,0,y))-y*y*(y*y/4-(1+r)*y/3+r/2))==0
print('47 standalone size-eight derivative profiles; exact rank-seven determinant')
print('literal unary functional, all factorized terminal tests, and both unique exterior roots verified')
