"""Exact early rational two-head accessory gates. Python 3 + SymPy."""

from math import prod
import sympy as s

X, x, y = s.symbols("X x y")
J5, J6 = [s.expand(s.jacobi(n, 0, 1, 2*X-1)) for n in (5, 6)]
L6 = s.expand(s.legendre(6, 2*X-1))
assert s.gcd(J5, J6) == 1

for fixed, p, roots, count, receipt in [
    (L6, 193, (37, 47, 51, 143, 147, 157), 30, 172),
    (J5, 2267, (412, 790, 1234, 1300, 1419), 20, 809),
]:
    H = s.Poly(fixed, X)
    assert H.degree() == len(set(roots)) and int(H.LC()) % p
    assert all(z and H.eval(z) % p == 0 for z in roots)
    values = []
    for a in roots:
        for b in roots:
            if a == b:
                continue
            G = s.Poly(s.prod(X-z for z in roots if z not in (a,b)), X)
            values.append(sum(int(c)*pow(a,i+2,p)*pow(i+2,-1,p)
                              for (i,),c in G.terms()) % p)
    assert len(values) == count and prod(values) % p == receipt
    print(f"fixed {H.degree()}: {count} gauges, residue {receipt} mod {p}")

K, rem = s.div(J5.subs(X,x)*J6 - J6.subs(X,x)*J5, X-x, X)
assert rem == 0
D = s.expand(K.subs(X,y))
G, rem = s.div(K, X-y, X)
assert s.expand(rem-D) == 0
assert s.Poly(G,X).LC() == s.expand(s.Poly(J6,X).LC()*J5.subs(X,x))
terms = s.Poly(G,X).terms()
def R(j, z):
    return sum(a*z**(i+j+1)/(i+j+1) for (i,),a in terms)
def primitive(f):
    return s.Poly(s.cancel(f),x,y).clear_denoms()[1].primitive()[1].as_expr()
A = primitive(R(1,x)/x**2)
B = primitive((x*J5.subs(X,x)*(x*R(1,y)-R(2,y)) +
               y*J5.subs(X,y)*R(2,x))/(x*y))
assert [(s.degree(f,x),s.degree(f,y)) for f in (D,A,B)] == [(5,5),(9,4),(11,9)]
U, V = [s.Poly(s.resultant(D,T,y),x,domain=s.QQ) for T in (A,B)]
assert (U.degree(),V.degree()) == (65,100)
j = s.Poly(J5.subs(X,x),x,domain=s.QQ)
assert s.gcd(U,V).monic() == (j**5).monic()
U = U.exquo(j**5).clear_denoms()[1].primitive()[1]
V = V.exquo(j**9).clear_denoms()[1].primitive()[1]
assert (U.degree(),V.degree()) == (40,55)
a,b = [s.Poly(t,x,modulus=13) for t in (U,V)]
assert [(t.degree(),t.LC()%13) for t in (a,b)] == [(40,5),(55,6)]
assert a.resultant(b)%13 == 11
def asc(t): return [int(c)%13 for c in reversed(t.all_coeffs())]
assert asc(a) == [6,4,11,5,11,8,5,6,0,9,7,6,3,10,6,6,11,2,12,9,9,4,11,3,5,3,4,6,8,1,9,8,9,4,6,7,1,10,1,10,5]
assert asc(b) == [3,8,12,2,4,8,7,0,10,11,9,7,11,10,5,11,9,12,11,4,0,3,5,2,3,8,8,2,0,7,10,11,8,11,4,11,8,8,11,2,1,12,6,6,7,9,11,5,7,2,8,5,6,3,12,6]
def modpoly(coeffs):
    return s.Poly(sum(c*x**i for i,c in enumerate(coeffs)),x,modulus=13)
L = modpoly([11,5,5,2,5,6,9,11,11,3,7,6,3,1,11,1,8,9,12,9,6,0,5,3,7,8,3,0,9,3,7,6,6,4,9,6,12,3,9,3,3,4,7,7,2,4,6,1,5,6,2,6,11,6,3])
M = modpoly([0,10,3,0,10,6,2,8,11,2,3,8,4,11,10,1,4,1,3,1,3,1,8,1,6,4,1,5,11,3,2,10,11,2,10,5,12,10,8,4])
assert a*L+b*M == modpoly([1])
print("variable contact: resultants 65/100; gcd J5^5; quotient residue 11 mod 13")
