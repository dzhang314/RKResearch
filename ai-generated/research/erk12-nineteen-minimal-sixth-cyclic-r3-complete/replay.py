"""Two actual paid quartic primitives; exact rational and modular checks."""
import sympy as s

X, x, y = s.symbols("X x y")
J5 = 462*X**5 - 1260*X**4 + 1260*X**3 - 560*X**2 + 105*X - 6
J6 = 1716*X**6 - 5544*X**5 + 6930*X**4 - 4200*X**3 + 1260*X**2 - 168*X + 7

def primitive(f, t, mark=0):
    return s.expand(sum(a*t**(j+mark+1)/s.Integer(j+mark+1)
                        for (j,), a in s.Poly(f,X).terms()))

for n, J in [(5, J5), (6, J6)]:
    assert all(primitive(J,1,k+1)==0 for k in range(n))
assert s.gcd(J5,J6)==1
S = J5.subs(X,x)
R, r = s.div(S*J6 - J6.subs(X,x)*J5, X-x, X)
assert r == 0
Q, D = s.div(R, X-y, X)
I = s.expand(60*primitive(Q,x,1)/x**2)
H = s.expand(60*(primitive(Q,1)-primitive(Q,y)))
assert [(s.degree(f,x),s.degree(f,y)) for f in (D,I,H)] == [(5,5),(9,4),(5,5)]
assert all(c.is_Integer for f in (D,I,H) for c in s.Poly(f,x,y).coeffs())
assert [s.expand(s.Poly(f,y).LC()-k*1716*S)
        for f,k in zip((D,I,H),(1,30,-137))] == [0]*3
A, B = (s.Poly(s.resultant(D,f,y),x) for f in (I,H))
assert [A.degree(),B.degree()] == [65,50]
assert s.gcd(A,B).monic() == s.Poly(S,x).monic()

p = 71
a, b, j5, j6 = [s.Poly(f,x,modulus=p) for f in (A,B,S,J6.subs(X,x))]
assert [a.degree(),b.degree(),int(a.LC())%p,int(b.LC())%p] == [65,50,12,14]
assert s.gcd(a,b) == j5.monic()
assert s.gcd(j5,j6).degree() == 0

# Check the fixed-degree modular specialization for an entire interpolation grid.
# When D's lead vanishes, the Sylvester top column vanishes even if the
# specialized polynomials (with their now smaller degrees) have a nonzero resultant.
for z in range(66):
    D_z,I_z,H_z = [s.Poly(f.subs(x,z),y,modulus=p) for f in (D,I,H)]
    if D_z.degree() == 5:
        assert I_z.degree() == 4 and H_z.degree() == 5
        assert (int(a.eval(z)-D_z.resultant(I_z))%p,
                int(b.eval(z)-D_z.resultant(H_z))%p) == (0,0)
    else:
        assert I_z.degree() < 4 and H_z.degree() < 5
        assert (a.eval(z),b.eval(z)) == (0,0)
print("quartic mismatch pencil: characteristic-zero and mod-71 gcd are J5, degrees 65/50 preserved")
