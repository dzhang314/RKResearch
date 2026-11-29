#!/usr/bin/env python3
"""Independent exact non-Lobatto scalar audit; no imports from author replay."""
import sympy as s

x, p, w, q = s.symbols("x p w q")
L = 42*x**4 - 84*x**3 + 56*x**2 - 14*x + 1
H = x*L
A = 462*x**5 - 1050*x**4 + 840*x**3 - 280*x**2 + 35*x - 1
B = 126*x**4 - 224*x**3 + 126*x**2 - 24*x + 1


def at(poly, z):
    return poly.subs(x,z)


def J(poly, z=1):
    return s.integrate(poly,(x,0,z))


def div_exact(a,b,z):
    g,r = s.div(a,b,z)
    assert r == 0
    return s.expand(g)


def D(z):
    return div_exact(at(A,z)*at(B,p)-at(A,p)*at(B,z), z-p,z)


# Derive rather than presume the correct right-anchored Jacobi family.
assert s.resultant(A,B,x) == 964197696
for poly,deg in [(A,5),(B,4)]:
    assert all(J((1-x)*x**j*poly)==0 for j in range(deg))
gram=s.Matrix(4,4,lambda i,j: s.Rational(1, (i+j+1)*(i+j+2)))
assert gram.det() != 0
assert A+B == s.expand(11*H)
F = div_exact(at(H,w)*p**5-w**3*(10*p**2-15*p*w+6*w**2)*at(H,p),
              p*w*(w-p),w)
U = x*x*(x-p)**2
W = (1-x)**2*(x-q)**2
G = s.expand(12600*J((w*U-x*U+J(U,x))*W))
assert G.as_poly(p,w,q).domain == s.ZZ
E = s.resultant(D(w),F,w)
quot = div_exact(E,23958*at(L,p)**3,p)
assert s.degree(quot,p) == 20
assert s.Poly(quot,p).all_coeffs()[-4:] == [-4639740,203112,-5544,72]
print("right-anchored Jacobi resultant: 964197696")
print("first projection: 23958 * L4(p)^3 * degree-20 integer polynomial")

for case,dq,degrees,expected in [
    ("q != p (also permits q=w)",D(q),(80,68),(23958,23958)),
    ("q = p",q-p,(20,17),(22,2)),
]:
    R=s.resultant(dq,G,q)
    S=(s.resultant(D(w),R,w),s.resultant(F,R,w))
    assert tuple(s.degree(t,p) for t in S)==degrees
    gcds=tuple(s.gcd(E,t) for t in S)
    assert gcds==expected
    print(case, "degrees",degrees, "integer gcds",gcds)

# The historical reconstruction also stripped q=w. Audit every division.
dq,rem=s.div(D(q),q-w,q)
assert s.expand(rem-D(w))==0
R=s.resultant(dq,G,q)
S=(s.resultant(D(w),R,w),s.resultant(F,R,w))
assert tuple(s.degree(t,p) for t in S)==(92,87)
assert tuple(s.gcd(E,t) for t in S)==(23958,23958)
print("branch excluding q=w: degrees (92,87), gcds (23958,23958)")

# Correct cardinal weights for the two finite Lobatto audit places:
# integrate on all six nodes, including reflected zero; do not attach the
# weights of a shifted X-weighted rule to the five nonterminal nodes.
for prime in [373,419]:
    roots=[i for i in range(prime) if int(at(L,i))%prime==0]
    assert len(roots)==4
    Z=[0,1]+roots
    weights={}
    for k in Z:
        cardinal=s.prod(x-z for z in Z if z!=k)
        divisor=int(at(cardinal,k))%prime
        y=s.Rational(J(cardinal))
        weights[k]=(int(y.p)*pow(int(y.q)*divisor,-1,prime))%prime
    assert all(weights.values())
    assert all(sum(weights[z]*pow(z,i,prime) for z in Z)%prime
               ==pow(i+1,-1,prime) for i in range(10))
    print(f"F{prime}: nodes {Z}, ordinary weights {[weights[z] for z in Z]}")
