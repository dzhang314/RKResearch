"""Exact elimination for the shared moment equations in §§12, 13 and 17. Run with Python/SymPy and assertions."""
from sympy import ZZ, ring, Poly, Symbol
from sympy.polys.galoistools import gf_add, gf_mul, gf_neg, gf_rem, gf_gcdex, gf_pow_mod

def det(*rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * det(*(r[:i]+r[i+1:] for r in rows[1:]))
               for i, a in enumerate(rows[0]))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def D(t):
    return 132*t**5-330*t**4+300*t**3-120*t**2+20*t-1

# Integer multiples of the Hankel moments and the two rows.
R, x, y = ring('x,y', ZZ)
h = [27720//((i+2)*(i+3)) for i in range(10)]
m = [x*y*a - (x+y)*b + c for a,b,c in zip(h,h[1:],h[2:])]
def moment_data(n):
    cols = [m[i:i+n] for i in range(n+1)]
    d = det(*cols[:n])
    v = [det(*(cols[:i]+[cols[-1]]+cols[i+1:n])) for i in range(n)]
    def advance(r):   # r adj(27720 M_0) (27720 M_1)
        return [d*a for a in r[1:]] + [dot(r,v)]
    return d,v,advance

d,v,advance = moment_data(4)

def e(t,i):
    return (60//(i+3))*t**(i+2) - (60//(i+2))*x*t**(i+1)

p = [(60//(i+2))*x**i for i in range(4)]
q = [(D(x)*e(y,i)-D(y)*e(x,i)).exquo(y-x) for i in range(4)]
s, u = advance(p), advance(q)
def minor(a,b):
    return det(p,q,a,b).exquo(d).primitive()[1]
A, B, C = minor(s,u), minor(s,advance(s)), minor(u,advance(u))
assert [(f.degree(x), f.degree(y)) for f in (A,B,C)] == [(20,12),(22,12),(26,20)]

# Interpolate the exact resultant in x from degree-preserving specializations.
X = Symbol('x')
def resultant(f,g):
    a,b = f.degree(y),g.degree(y)
    n = f.degree(x)*b + g.degree(x)*a
    values = []
    for i in range(1,n+2):
        l,r = f.evaluate(x,i),g.evaluate(x,i)
        assert (l.degree(),r.degree()) == (a,b)
        values.append(int(Poly.from_list(l.to_dense(), X).resultant(Poly.from_list(r.to_dense(), X))))
    coeff, basis, fact = [0]*(n+1), [1], 1
    for i in range(1,n+2):
        k, remainder = divmod(values[0],fact)
        assert not remainder
        for j,w in enumerate(basis):
            coeff[j] += k*w
        basis = [a-i*b for a,b in zip([0]+basis, basis+[0])]
        fact *= i
        values = [b-a for a,b in zip(values,values[1:])]
    return Poly.from_list(coeff[::-1], X).primitive()[1]

# Quadratic (§12): d=0; both 3-by-3 minors vanish.
_,_,advance3 = moment_data(3)
def quadratic(r):
    return resultant(d,det(p[:3],q[:3],advance3(r[:3])))
D4 = Poly(42*X**4-84*X**3+56*X**2-14*X+1, X)
assert quadratic(p).gcd(quadratic(q)) == Poly(D(X),X)**4 * D4**3
print("Quadratic excluded when D4(x) D5(x) is nonzero.",flush=True)

# Cubic (§§13, 17).
ab, ac = resultant(A,B),resultant(A,C)
assert (ab.degree(), ac.degree()) == (468,678)
E = Poly((X*D(X)).diff(X),X)
G = next(s for s,k in ab.sqf_list()[1] if k==1)
assert G.degree() == 156
common = Poly(X,X)**26 * Poly(D(X),X)**36*E**2*G
f,g = ab.exquo(common), ac.exquo(common)
assert f.LC()%1009 and f.set_modulus(1009).gcd(g.set_modulus(1009)).degree()==0

# Quotient by a univariate polynomial, using descending GF coefficient lists.
l = 1009
def inv(i):
    return pow(i,-1,l)
class K:
    def __init__(self,v):
        self.a = v if isinstance(v,list) else ([v%l] if v%l else [])
    def __add__(self,t):
        return K(gf_add(self.a,asK(t).a,l,ZZ))
    __radd__ = __add__
    def __neg__(self):
        return K(gf_neg(self.a,l,ZZ))
    def __sub__(self,t):
        return self + (-t)
    def __rsub__(self,t):
        return t + (-self)
    def __mul__(self,t):
        return K(gf_rem(gf_mul(self.a,asK(t).a,l,ZZ),modulus,l,ZZ))
    __rmul__ = __mul__
    def __pow__(self,n):
        return K(gf_pow_mod(self.a,n,modulus,l,ZZ))
    def inverse(self):
        a,_,g = gf_gcdex(self.a,modulus,l,ZZ)
        assert g == [1] and (self*K(a)).a == [1]
        return K(a)
def asK(a):
    return a if isinstance(a,K) else K(int(a))

def value(f):
    return [K(gf_rem([int(c)%l for c in f.coeff_wrt(y,i).drop(y).to_dense()],modulus,l,ZZ))
            for i in range(f.degree(y)+1)]
def combine(a,b):   # ideal membership only: no division in a possible product of fields
    while b:
        if len(a) >= len(b):
            a = [v*b[-1]-w*a[-1] for v,w in zip(a,[0]*(len(a)-len(b))+b)]
            while a and not a[-1].a:
                a.pop()
        else:
            a,b = b,a
    a[-1].inverse()
    return a

for poly in (E,G):
    assert poly.LC()%l and poly.set_modulus(l).is_sqf
    modulus = [int(c)%l for c in poly.all_coeffs()]
    xx = K([1,0])
    value(A)[-1].inverse()  # y integral
    if poly == E:
        def strip(f):
            r = f.compose(y,x)
            assert Poly.from_list(r.drop(y).to_dense(),X).rem(E).is_zero
            return value((f-r).exquo(y-x))
        assert len(combine(strip(A),strip(B))) == 1
    else:
        a0,a1 = combine(value(A),value(B))
        yy = -a0*a1.inverse()
print("Exceptional derivative branch excluded; linear relation for y.",flush=True)

def substitute(f):
    assert f.degree(y) < len(ypow)
    return dot(value(f),ypow)
ypow = [yy**i for i in range(12)]
rows = [[substitute(a) for a in r] for r in [p,q,s]]
cf = [(-1)**i * det(*(r[:i]+r[i+1:] for r in rows)) for i in range(4)]
scale = cf[3].inverse()
cf = [c*scale for c in cf]
# The last row of the right companion eigen-equation gives d*z=d*cf[2]+v[3].
z = cf[2] + substitute(v[3])*substitute(d).inverse()
assert all(not sum((substitute(m[i+j+1])-z*substitute(m[i+j]))*cf[j]
                   for j in range(4)).a for i in range(4))

# Also exclude §13's affine ratio K/F, without a valuation split (eta != 0).
def affine_row(r):
    def I(k):
        return sum(c*inv(i+k+1)*r**(i+k+1) for i,c in enumerate(cf))
    return [r*D(r), r*r*D(r), I(3)-(xx+yy)*I(2)+xx*yy*I(1)]
det(*map(affine_row,(xx,yy,z))).inverse()
print("The affine ratio in §13 is impossible.",flush=True)

# Reflected cubic (§17).
C0,B0,A0 = -sum(cf),cf[1]+2*cf[2]+3,-cf[2]-3
phi = [C0,B0,A0,K(1)]
a = 1-z
def reduce3(r):
    for j in range(len(r)-1,2,-1):
        for i in range(3):
            r[j-3+i] -= r[j]*phi[i]
    return r[:3]

# First forward determinant. Denominators are cleared before reduction.
J = [K(0),K(0)] + [c*inv(i+2) for i,c in enumerate(phi)] + [K(0)]
Ja = sum(c*a**i for i,c in enumerate(J))
d1 = reduce3([a*D(a)*c-Ja*w for c,w in zip(J,[0,-1,20,-120,300,-330,132])])
def test(t):
    u = -t*C0
    w = 3*sum(c*(2*t)**i for i,c in enumerate(phi)) - 4*t**3
    row = reduce3([K(0),K(0),4*t*t*u,4*t*t*w-4*t*u,u-4*t*w,w])
    return det(row,reduce3([K(0)]+row),d1)
# Each of the first two columns has t-degree at most five.
values = [test(i) for i in range(11)]
H, basis = [K(0)]*11,[1]
for i in range(11):
    for j,c in enumerate(basis):
        H[j] += c*values[0]
    basis = [(v-i*w)*inv(i+1)%l for v,w in zip([0]+basis,basis+[0])]
    values = [b-a for a,b in zip(values,values[1:])]
assert len(combine(H,[C0,3*B0,8*A0,K(20)])) == 1
print("First forward determinant and derivative incompatible at all residual roots.")
