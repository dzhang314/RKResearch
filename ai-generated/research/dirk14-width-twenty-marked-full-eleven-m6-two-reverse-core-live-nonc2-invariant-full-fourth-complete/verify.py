#!/usr/bin/env python3
"""Two exact moving-pencil gates for the remaining split shared label."""
import sys
import sympy as s
from sympy.polys.matrices import DomainMatrix

direct = len(sys.argv) > 1 and sys.argv[1] == "direct"
x, a, y, u, v = s.symbols("x a y u v")
K6 = 3432*x**6-9504*x**5+9900*x**4-4800*x**3+1080*x**2-96*x+2
K7 = 12870*x**7-42042*x**6+54054*x**5-34650*x**4+11550*x**3-1890*x**2+126*x-2
assert s.degree(s.gcd(K6, K7), x) == 0
for j,K in ((6,K6),(7,K7)):
    assert s.expand((1-x)*K-s.legendre(j,2*x-1)+s.legendre(j+1,2*x-1)) == 0
k = K6.subs(x,a)
N = k*K7-K7.subs(x,a)*K6
if direct:
    def dq(poly):
        p = s.Poly(poly,x)
        return s.Add(*(p.nth(i)*sum(x**j*a**(i-1-j) for j in range(i))
                       for i in range(1,p.degree()+1)))
    R = s.expand(k*dq(K7)-K7.subs(x,a)*dq(K6))
else:
    R = s.Poly(N,x,domain=s.QQ[a]).exquo(s.Poly(x-a,x,domain=s.QQ[a])).as_expr()
assert s.expand((x-a)*R-N) == 0
F = s.Poly(s.expand(R.subs(x,a*y)),y,domain=s.QQ[a])
assert F.degree()==6 and s.expand(F.LC()-12870*a**6*k)==0
Q = s.Poly(sum(F.nth(i)*sum(y**j/s.Integer(i-j) for j in range(i))
               for i in range(1,7)),y,domain=s.QQ[a])
assert Q.degree()==5 and Q.LC()==F.LC()

def pol(aexpr):
    return s.Poly(aexpr,a,domain=s.QQ)

def gcdall(ps):
    g = pol(0)
    for p in ps:
        g = s.gcd(g,pol(p))
    return g.monic()

def remove_guards(g,guards):
    h = pol(guards)
    while True:
        d = s.gcd(g,h)
        if d.degree() <= 0:
            return g.degree() == 0
        g = g.exquo(d)

def sylvester_columns(F,Q,x):
    n,m = F.degree(),Q.degree()
    cols = [F*s.Poly(x**j,x,domain=s.QQ[a]) for j in range(m)]
    cols += [Q*s.Poly(x**j,x,domain=s.QQ[a]) for j in range(n)]
    return s.Matrix([[p.nth(i) for p in cols] for i in range(n+m)])

def exact_det(M):
    dm=DomainMatrix.from_Matrix(M).convert_to(s.QQ[a])
    return dm.domain.to_sympy(dm.det())

if direct:
    M=sylvester_columns(F,Q,y)
    minors=[exact_det(M.extract(list(range(1,11)),[j for j in range(11) if j!=i]))
            for i in (0,1)]
    assert all(pol(z).degree()==120 for z in minors)
    assert remove_guards(gcdall(minors),a*k)
else:
    sr=s.subresultants(F,Q)
    assert [p.degree() for p in sr]==list(range(6,-1,-1))
    g=gcdall([c for p in sr[-2:] for c in p.all_coeffs()])
    assert g == pol(a**36*k**6).monic()
print("Proper shared root: no quartic divisor with its first two scalar moments zero.")

# Terminal label sigma=1.
D=a*a-6*a+6
w=s.symbols("w")
p=y**3+u*y*y+v*y+w
mom=[s.integrate(y**j*(a*y-1)*p,(y,0,1)) for j in range(2)]
mat=s.Matrix([[e.coeff(z) for z in (v,w)] for e in mom])
assert s.expand(mat.det()+D/72)==0
vs=-(6*a*a*u+6*a*a-32*a*u-30*a+30*u+27)/(5*D)
ws=(3*a*a*u+4*a*a-12*a*u-15*a+10*u+12)/(10*D)
assert all(s.cancel(m.subs({v:vs,w:ws}))==0 for m in mom)
pc=y**3+u*y*y+vs*y+ws

def monic_remainder(poly,divisor):
    if not direct:
        return s.rem(poly,divisor,y)
    # Independent descending coefficient cancellation.
    rem=s.Poly(poly,y)
    d=s.Poly(divisor,y)
    assert d.LC()==1
    for j in range(rem.degree(),d.degree()-1,-1):
        c=rem.nth(j)
        rem=s.Poly(s.expand(rem.as_expr()-c*y**(j-d.degree())*divisor),y)
        rem=s.Poly(s.Add(*(s.cancel(v)*y**k for (k,),v in rem.terms())),y)
    assert rem.degree()<d.degree()
    return rem.as_expr()

E=[]
r=s.Poly(monic_remainder(F.as_expr(),pc),y)
for c in r.all_coeffs():
    num,den=s.fraction(s.cancel(c))
    assert remove_guards(pol(den),D)
    p0=s.Poly(num,a,u,domain=s.QQ)
    while p0.eval(a,0).is_zero:
        p0=p0.exquo(s.Poly(a,a,u,domain=s.QQ))
    E.append(p0.as_expr())
assert [s.Poly(e,a,u).total_degree() for e in E]==[18,19,20]
assert [s.degree(e,u) for e in E]==[4,4,4]
if direct:
    resultants=[exact_det(sylvester_columns(s.Poly(E[i],u,domain=s.QQ[a]),
                                           s.Poly(E[j],u,domain=s.QQ[a]),u))
                for i,j in ((0,1),(0,2))]
    assert [pol(z).degree() for z in resultants]==[116,120]
else:
    resultants=[s.resultant(E[i],E[j],u) for i,j in ((0,2),(1,2))]
    assert [pol(z).degree() for z in resultants]==[120,124]
assert gcdall(resultants) == pol(a**16*D**6*k**4).monic()
print("Terminal label: nonsingular two-moment cubic divisor excluded.")

rhs=s.Matrix(mom).subs({v:0,w:0})
compat=[s.factor(s.rem(z,D,a)) for z in mat.adjugate()*rhs]
assert s.expand(compat[0]+(2*a-3)*(2*u+3)/360)==0
assert s.expand(compat[1]-(3*a-4)*(2*u+3)/720)==0
for guard in (2*a-3,3*a-4,a/2-1):
    assert s.degree(s.gcd(guard,D),a)==0
wsing=-(10*a*v-6*a+3)/60
assert all(s.rem(s.expand(m.subs({u:s.Rational(-3,2),w:wsing})),D,a)==0 for m in mom)
Fp=sum(s.rem(c,D,a)*y**i for (i,),c in F.terms())
psing=y**3-s.Rational(3,2)*y*y+v*y+wsing
Es=[s.rem(c,D,a) for c in s.Poly(monic_remainder(Fp,psing),y).all_coeffs()]
assert [(s.degree(e,v),s.degree(e,a)) for e in Es]==[(2,1)]*3
if direct:
    res=exact_det(sylvester_columns(s.Poly(Es[0],v,domain=s.QQ[a]),
                                   s.Poly(Es[1],v,domain=s.QQ[a]),v))
    assert s.degree(s.gcd(res,D),a)==0
else:
    assert s.groebner([D]+Es,a,v,order="grevlex").polys == [s.Poly(1,a,v,domain=s.QQ)]
print("Terminal label: singular two-moment cubic divisor excluded.")
