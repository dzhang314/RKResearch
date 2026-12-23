"""Exact rational contraction certificate for a real scalar-only repeat model.

This is deliberately NOT a DIRK tableau. It shows that the six disjoint
primitive moments and the two shifted-fifth moments, even with two
distinct real clocks in (0,1) and nonzero contact products, do not
exclude the remaining repeat carrier by themselves.
"""
import sympy as s

# F = X**2(1 + a3 X + a4 X**2 + a5 X**3 + a6 X**4)
# H = (1-X)(h0 + h1 X + h2 X**2 + h3 X**3 + X**4)
a3, a4, a6, h0, h2, h3 = s.symbols("a3 a4 a6 h0 h2 h3")
v = [a3, a4, a6, h0, h2, h3]
a = [1, a3, a4, s.Rational(-962181, 50000), a6]
h = [h0, s.Rational(-2811, 50000), h2, h3, 1]


def moment(k):
    return sum(s.sympify(h[j])/((k+j+1)*(k+j+2)) for j in range(5))


# Six shifted primitive moments against H.
f = s.Matrix([s.expand(sum(s.sympify(a[i])*moment(n+c+j)
                           /s.prod(n+k for k in range(1, j+1))
                           for i,n in enumerate(range(2,7))))
              for c,j in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]])
m = [s.expand(sum(s.sympify(a[i])*n*moment(n-1+j)
                  for i,n in enumerate(range(2,7)))) for j in range(4)]

# All following verification is exact rational arithmetic. The center
# was obtained by numerical exploration, not trusted as an exact root.
x0 = s.Matrix([s.Rational(str(q)) for q in [
    "-7.2181865295225863028884",
    "18.1602948608821652388815",
    "7.3309533128127707748942",
    "0.0004160786119779870842",
    "0.5165119185339717796658",
    "-1.3487709210968391971088",
]])
r = s.Rational(1, 10**18)
at = dict(zip(v,x0))
J = f.jacobian(v)
A = J.subs(at).inv()
res = max(abs(i) for i in A*f.subs(at))
H = [A*J.diff(k) for k in v]  # constant matrices, since f is quadratic
L = r*max(sum(abs(M[i,j]) for M in H for j in range(6)) for i in range(6))
assert L < s.Rational(1,1000)
assert res + r*L < r
# x -> x - A f(x) maps the closed infinity-norm box to itself and is
# a contraction. Its fixed point is an exact root of f.

# Certify each moment on the entire box by its exact quadratic Taylor bound.
def enclosure(p):
    center = p.subs(at)
    err = r*sum(abs(s.diff(p,k).subs(at)) for k in v)
    err += r*r*sum(abs(s.diff(p,k,l)) for k in v for l in v)/2
    return center-err, center+err


def add(a,b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    q = [i*j for i in a for j in b]
    return min(q), max(q)


def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(1/b[1],1/b[0]))


m0,m1,m2,m3 = map(enclosure,m)
Delta = sub(mul(m0,m2),mul(m1,m1))
assert Delta[1] < 0
sigma = div(sub(mul(m0,m3),mul(m1,m2)),Delta)
pi = div(sub(mul(m1,m3),mul(m2,m2)),Delta)
disc = sub(mul(sigma,sigma),mul((4,4),pi))
assert disc[0] > s.Rational(1,2)
assert 0 < sigma[0] < sigma[1] < 2 and pi[0] > 0
assert add(sub((1,1),sigma),pi)[0] > 0
# Thus the roots x,y of Z^2 - sigma*Z + pi are distinct in (0,1)
# (positive product and sum, sum<2 and (1-x)(1-y)>0).
# By construction m2=sigma*m1-pi*m0 and m3=sigma*m2-pi*m1,
# giving the two remaining shifted-fifth moments. Delta!=0 means
# both two-clock contact coefficients are nonzero.
print("Exact contraction certificate passed; radius 1e-18, real two-clock discriminator > 1/2")
print("sum interval", [float(q) for q in sigma],
      "product interval", [float(q) for q in pi])

# The two model polynomials are even real-rooted, with their remaining
# four roots strictly interior and distinct. Check alternating signs
# at rational brackets for the two quartics G/X and H/(1-X).
X = s.Symbol("X")
g = sum(s.sympify(a[i])*n*X**(n-2) for i,n in enumerate(range(2,7)))
hpoly = sum(s.sympify(h[i])*X**i for i in range(5))


def isolate_four(poly, pairs):
    for l,u in pairs:
        left=enclosure(poly.subs(X,s.Rational(l,1000)))
        right=enclosure(poly.subs(X,s.Rational(u,1000)))
        assert mul(left,right)[1] < 0
    assert all(0<l<u<1000 for l,u in pairs)
    assert all(pairs[i][1]<pairs[i+1][0] for i in range(3))


isolate_four(g,[(165,167),(448,451),(693,696),(877,879)])
isolate_four(hpoly,[(7,9),(169,172),(394,397),(774,777)])
print("All non-anchor roots of G,H isolated in (0,1)")

# Even the middle clocks can be embedded in a real proper Jacobi hull.
# The hull is not asserted to have the required allocation of G,H zeros.
def point(x):
    x=s.Rational(x)
    return x,x


def evalpoly(poly, box):
    q=point(0)
    for c in s.Poly(poly,X).all_coeffs():
        q=add(mul(q,box),point(c))
    return q


def clock_poly(z):
    return add(sub(point(z*z),mul(sigma,point(z))),pi)


ybox=(s.Rational("0.2827605836"),s.Rational("0.2827605839"))
xbox=(s.Rational("0.9925516418"),s.Rational("0.9925516420"))
for l,u in (xbox,ybox):
    assert mul(clock_poly(l),clock_poly(u))[1]<0
D6=s.Poly(s.diff(s.legendre(7,2*X-1),X),X).monic().as_expr()
D5=s.Poly(s.diff(s.legendre(6,2*X-1),X),X).monic().as_expr()
dx=div(evalpoly(D5,xbox),evalpoly(D6,xbox))
dy=div(evalpoly(D5,ybox),evalpoly(D6,ybox))
kappa=div(sub(xbox,ybox),sub(dx,dy))
tau=sub(xbox,mul(kappa,dx))
assert kappa[0]>0
assert s.gcd(s.Poly(D6,X),s.Poly(D5,X)).degree()==0


def hull(z):
    return sub(mul(sub(point(z),tau),evalpoly(D6,point(z))),
               mul(kappa,evalpoly(D5,point(z))))


hull_brackets=[(-20,-17),(107,109),(282,284),(493,496),
               (704,707),(879,882),(992,994)]
for l,u in hull_brackets:
    assert mul(hull(s.Rational(l,1000)),hull(s.Rational(u,1000)))[1]<0
assert all(hull_brackets[i][1]<hull_brackets[i+1][0] for i in range(6))
assert hull_brackets[0][1]<0<hull_brackets[1][0]
assert hull_brackets[-1][1]<1000
print("Seven distinct real proper Jacobi hull roots also isolated")
