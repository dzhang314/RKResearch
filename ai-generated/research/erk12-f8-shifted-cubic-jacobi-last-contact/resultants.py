"""Exact canonical forward-contact resultant, independently checked by Sylvester values."""
import sympy as S
from flint import fmpz_mat

X, b, L = S.symbols("X b L")
K = lambda x: x*(x-1)
G = lambda x: 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
a = (24-45*b+20*b*b)/(30*(1-b)**2)
v = 2*a/b
omega = v**3*(3*v*v-15*v+20)/16
q = []
for j in range(4):
    A = S.integrate(K(X)*X**j, X)
    q.append(S.cancel((A.subs(X,L)-L*G(L)*A.subs(X,1))/K(L)))
assert S.cancel(G(1)-1) == 0
assert all(S.integrate(K(X)*G(X)*X**j,(X,0,1)) == 0 for j in range(5))
# Each of these is the true terminal contact on one displayed kernel polynomial.
f = (q[2]-(a+b)*q[1]+a*b*q[0],
     q[3]-(a+b)*q[2]+a*b*q[1],
     K(a)*(q[1]-a*q[0])-omega*K(b)*(q[1]-b*q[0]))
P, C, E = [], [], []
for g in f:
    num, den = S.fraction(S.cancel(g))
    c, p = S.Poly(num,L,domain=S.QQ[b]).primitive()
    P.append(p)
    C.append(c.as_expr())
    E.append(S.factor(den))
assert C[:2] == [1,1]
content = (10*b*b-15*b+6)*(20*b*b-45*b+24)*(30*b**3-80*b*b+75*b-24)/6000
assert S.expand(C[2]-content) == 0
for e in E:
    z = S.Poly(e,b)
    while z.eval(0) == 0:
        z = z.exquo(S.Poly(b,b))
    while z.eval(1) == 0:
        z = z.exquo(S.Poly(b-1,b))
    assert z.degree() == 0 and not z.is_zero
assert S.factor(30*(1-b)**2*a) == 20*b*b-45*b+24
assert S.cancel(30*(1-b)**2*(a-b)+(30*b**3-80*b*b+75*b-24)) == 0
assert S.discriminant(10*b*b-15*b+6,b) == -15

p, q, r = (u.as_expr() for u in P)
bounds = [(u.degree(),S.Poly(u.as_expr(),b).degree()) for u in P]
assert bounds == [(4,3),(4,3),(4,6)]
def sylvester_value(F,G,t):
    """Fixed 4+4 slots, including specialization where a leading term drops."""
    f = [S.Poly(F,L).nth(i).subs(b,t) for i in range(4,-1,-1)]
    g = [S.Poly(G,L).nth(i).subs(b,t) for i in range(4,-1,-1)]
    den = S.ilcm(*(x.q for x in f))
    ten = S.ilcm(*(x.q for x in g))
    f, g = [int(x*den) for x in f], [int(x*ten) for x in g]
    m = [([0]*i+x+[0]*(3-i)) for x in (f,g) for i in range(4)]
    return S.Rational(int(fmpz_mat(m).det()), int(den*ten)**4)

R = []
for g, d in ((q,24),(r,36)):
    h = S.Poly(S.resultant(p,g,L),b)
    assert h.degree() == d
    for t in range(-d//2,d//2+1):
        assert h.eval(t) == sylvester_value(p,g,t)
    R.append(h)
assert S.gcd(*R).degree() == 0
# Independent Bezout over the rationals, not only a reduction modulo a prime.
g0,g1,g = S.gcdex(*R)
assert g.degree() == 0 and g0*R[0]+g1*R[1] == g
print("canonical contact: quartic degrees in L; b degrees 3,3,6")
print("all cleared denominators supported at b=0,1; third content positive or a=0,a=b")
print("exact Sylvester degrees 24,36; 25+37 independent specialized determinants, fixed degrees")
print("original resultants coprime over Q[b]; exact Bezout identity")
