"""Exact constant-pivot fourth restriction and real fifth collision."""
import sys
import sympy as S

mode = sys.argv[1]
x, s, t, u = S.symbols("x s t u")
R = S.QQ.poly_ring(s, t, u)
K = S.QQ.frac_field(t)

def prim(p):
    # L f = x^{-2} J(x f), including its polynomial value at zero.
    return S.Poly(sum(c*x**m[0]/(m[0]+2) for m,c in p.terms()), x, domain=p.domain)

def sylvester(p, q):
    m, n = p.degree(), q.degree()
    a, b = p.all_coeffs(), q.all_coeffs()
    rows = [[0]*i + a + [0]*(n-i-1) for i in range(n)]
    rows += [[0]*i + b + [0]*(m-i-1) for i in range(m)]
    return S.Matrix(rows).det(method="domain-ge")

V = S.Poly(x**3-s*x**2+t*x-u, x, domain=R)
X = S.Poly(x, x, domain=R)
F = [prim(X**k*V) for k in range(3)]
M = S.Matrix([[(f*X**i % V).nth(2) for i in range(3)] for f in F[:2]])
co = M.row(0).cross(M.row(1))
Q = S.Poly(360*sum(co[i]*x**i for i in range(3)), x, domain=R)
A = [Q*f % V for f in F]
assert [a.degree() for a in A] == [1,1,2]

E = 9*s*s*u-s*t*t-18*t*u
D = 4*s**3*u-s*s*t*t-18*s*t*u+4*t**3+27*u*u
Z = 27*s**3*u-6*s*s*t*t-126*s*t*u+25*t**3+216*u*u
omega = (A[1].mul_ground(A[0].nth(1))-A[0].mul_ground(A[1].nth(1))).mul_ground(-1)
assert omega == S.Poly(u*u*D*Z/360, x, domain=R)
assert S.expand(A[0].nth(1)+u*E/60)==0
G = F[0].mul_ground(A[1].nth(1))-F[1].mul_ground(A[0].nth(1))

R1 = (F[1]*A[0]-F[0]*A[1]).exquo(V.mul_ground(u))
R2 = (F[2]*omega-G*A[2]).exquo(V.mul_ground(u))
assert [R1.degree(), R2.degree()] == [2,3]
res = sylvester(R1,R2) if mode == "fast" else R1.resultant(R2)
expected = u**3*E**2*D**3*Z**2/S.Integer(1185137049600000)
assert R.convert(res) == R.convert(expected)
print("Exact padded (2,3) resultant forces the first-three affine slope to vanish.")

low = R1.as_expr().subs({s:0,t:0})
assert S.cancel(low-3*u*u*x/10)==0
U = t*t/(9*(1-2*t))
def special(p):
    return S.Poly(p.as_expr().subs(s,1).subs(u,U), x, domain=K)
d = t/(12*t-3)
D1 = 12*t*x-t-3*x
assert special(R1) == S.Poly(t*t*(3*t-1)*(10*t-3)*D1/(3240*(2*t-1)**2), x, domain=K)
assert special(omega) == S.Poly(t**8*(3*t-1)**3*(10*t-3)**2*(16*t-5)/
                                               (787320*(2*t-1)**6), x, domain=K)
assert special(A[0]).degree()==0 and not special(A[0]).is_zero
print("Specialized affine-constant chart forces the guarded fourth clock t/(12t-3).")

v = special(V)
X = S.Poly(x,x,domain=K)
v4 = v*(X-S.Poly(d,x,domain=K))
f0 = special(F[0])
qf = (special(Q).mul_ground(1/special(A[0]).nth(0)) if mode=="fast"
      else f0.invert(v))
assert (qf*f0 % v)==S.Poly(1,x,domain=K)
W4 = X**2*f0 - X*v4.mul_ground(S.Rational(1,5))
assert W4.degree()==4
f, g = prim(v4), prim(W4.exquo(X))
a, b = qf*f % v, qf*g % v
assert a.degree()<=1 and b.degree()<=2
if mode == "fast":
    r = (g*a-f*b).exquo(v4)
    assert r == S.Poly(-D1/(18*(16*t-5)),x,domain=K)
else:
    assert g*a-f*b == v4*S.Poly(-D1/(18*(16*t-5)),x,domain=K)
print("Exact fifth primitive/actual-head cross identity forces fifth clock = fourth.")
print("Marked C2 fifteen-label fifth-rank-four branch: exact arithmetic PASS.")
