#!/usr/bin/env python3
"""Exact common tap for the guarded raw17/11--12 repeat.

Historical filename; both placements now use this one check.
"""
import sympy as s

p = 1009
a, f, y, S, W = s.symbols("a f y S W")


def D5(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1


def L6(x):
    return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1


t = a/2
N = (a-t)*D5(a)*D5(t)*L6(y)-(L6(t)*D5(a)*(a-y)+L6(a)*D5(t)*(y-t))*D5(y)
K = s.Poly(s.cancel(N/(a*(y-a)*(y-t))), y, a).primitive()[1]
assert K.degree(y) == 4 and K.degree(a) == 8
assert all(c.is_Integer for c in K.coeffs())
k = [s.Poly(K.as_expr().coeff(y, i), a) for i in range(5)]

# Common nonzero a^2 removed from the projective moment scale.
m = [None, None, (a-2*f)*(a*a+2*a*f-2*f*f),
     a*f*(a*a-10*a*f+6*f*f), -2*a*a*f*f*(7*a-4*f),
     -10*a**3*f*f*(2*a-f), -5*a**4*f*f*(5*a-2*f)]
m[1] = 20*m[2]-120*m[3]+300*m[4]-330*m[5]+132*m[6]
I = s.Poly(m[2]-f*m[1], f, a)
F = s.Poly((m[3]-f*m[2])/2, f, a)
assert F.as_expr() == s.expand(-f*f*(5*a*a-6*a*f+2*f*f))
M = y**2*(6*y*y-15*a*y+10*a*a)/120
assert s.expand(sum(c*m[i+1] for (i,), c in s.Poly(M, y).terms())
                - a**4*f*(a-f)/12) == 0
# The same actual identity at physical 12 works with either beta or h.
b0, r0, mu, d0, c0, q0 = s.symbols("b0 r0 mu d0 c0 q0")
d2 = 4*(y-a/2)*r0-mu*y*(y-a)
q = (4*(y-a/2)*b0-d0*q0/c0)/(y*(y-a))
r3 = 4*(r0*q0-c0*d2*b0/d0)/(y-a)
assert s.cancel((y-a)*(y-a/2)*b0-q*y*(y-a)**2/4
                - d0*(y-a)*q0/(4*c0)) == 0
assert s.cancel((y-a)*mu*b0-q*(y-a)*r0
                - d0*(y-a)*r3/(4*y*c0)) == 0
K3 = (y-t)*(y*y-S*y+W)
G4 = (y-a)*K3
J4 = sum(c*m[i+2]/(i+2) for (i,), c in s.Poly(G4, y).terms())
A = -20*a*a+29*a*f-12*f*f
C = -a**3+22*a*a*f-30*a*f*f+12*f**3
assert s.expand(J4 + a**4*(K3.subs(y, f)-K3.subs(y, a)
                *f*(6*f*f-15*a*f+10*a*a)/a**3)/3
                + a*a*(a*f*A*(S-a)+C*W)/12) == 0
G = s.Poly(s.cancel((F.as_expr()*C+a*f*I.as_expr()*A)/f), f, a)
assert G.degree(f) == 6 and G.degree(a) == 8
assert all(c.is_Integer for c in G.coeffs())
assert (F.degree(a), F.degree(f), I.degree(a), I.degree(f)) == (2, 4, 5, 4)


def plus(u, v):
    r = [0]*max(len(u), len(v))
    for i, c in enumerate(u): r[i] = c
    for i, c in enumerate(v): r[i] = (r[i]+c) % p
    return r


def scale(u, factor):
    return [factor*c % p for c in u]


def mul(u, v):
    r = [0]*(len(u)+len(v)-1)
    for i, c in enumerate(u):
        for j, d in enumerate(v):
            r[i+j] += c*d
    return [c % p for c in r]


def ev(u, x):
    z = 0
    for c in reversed(u): z = (z*x+c) % p
    return z


def cols(P):
    return [[int(P.coeff_monomial(f**i*a**j)) % p
             for j in range(P.degree(a)+1)] for i in range(P.degree(f)+1)]


kcols = [[int(q.nth(i)) % p for i in range(q.degree()+1)] for q in k]
fcols, icols, gcols = map(cols, (F, I, G))


def specialize(coeffs, x):
    return [ev(row, x) for row in coeffs]


def second(x, Kx):
    _, k1, k2, k3, k4 = Kx
    Fx, Ix = specialize(fcols, x), specialize(icols, x)
    Ex = plus(scale(Ix, x), scale(Fx, -1))
    Sx = [(-k3-x*k4) % p, (-k4) % p]  # S_n - a k_4
    Tx, Px = [k2, k3, k4], scale([k1, k2, k3, k4], -1)
    Dx = plus(plus(scale(mul(Sx, Fx), x), mul(Ix, Px)), scale(mul(Tx, Fx), -1))
    return plus(plus(scale(mul(mul(Fx, Ex), mul(Ex, Px)), k4),
                     scale(mul(mul(Sx, Fx), mul(Ex, Dx)), -1)),
                mul(Ix, mul(Dx, Dx)))


def sylvester(Kx, Hx, n):
    m = 4
    if len(Hx) > n+1:
        assert not any(Hx[n+1:])
    Hp = (Hx+[0]*(n+1-len(Hx)))[:n+1]
    A = ([[0]*i+Kx[::-1]+[0]*(n-1-i) for i in range(n)]
         + [[0]*i+Hp[::-1]+[0]*(m-1-i) for i in range(m)])
    det = 1
    for i in range(m+n):
        j = next((j for j in range(i, m+n) if A[j][i] % p), None)
        if j is None: return 0
        if j != i:
            A[j], A[i] = A[i], A[j]
            det = -det
        d = A[i][i] % p
        det = det*d % p
        inv = pow(d, -1, p)
        for j in range(i+1, m+n):
            v = A[j][i]*inv % p
            if v:
                for k in range(i+1, m+n):
                    A[j][k] = (A[j][k]-v*A[i][k]) % p
    return det % p


def reconstruct(values):
    r, base = [0], [1]
    for x, b in enumerate(values):
        d = (b-ev(r, x))*pow(ev(base, x), -1, p) % p
        r = plus(r, scale(base, d))
        base = mul(base, [(-x) % p, 1])
    return s.Poly.from_list(r[::-1], a, modulus=p)


def sample(x, n):
    Kx = specialize(kcols, x)
    Hx = specialize(gcols, x) if n == 6 else second(x, Kx)
    return sylvester(Kx, Hx, n)


# deg_a(F,I,E) <= (2,5,6), deg_f(F,I,E) <= (4,4,4);
# deg_a(D_n) <= 13, deg_f(D_n) <= 7.
# The three terms of B_* have a-degrees <= 30,30,31
# and f-degrees <= 15,16,18, so pad to 18.
bounds = (4*8+6*8, 4*31+18*8)
R, T = [reconstruct([sample(x, n) for x in range(d+1)])
        for n, d in zip((6, 18), bounds)]
assert (R.degree(), T.degree()) == bounds
for n, d, norm in zip((6, 18), bounds, (R, T)):
    for x in (d+1, d+6, p-1):
        assert (int(norm.eval(x))-sample(x, n)) % p == 0
assert s.gcd(R, T).is_one
print("guarded raw17 / both 11--12 placements:", bounds, "mod 1009 gcd 1")

# The genuine grade-five prefix test of the 11/12 ingress.
def original_late_start_determinants():
    x, v, w = s.symbols("x v w")
    L = y*(y-a)**2/4
    def J(P):
        return sum(c*y**(i+1)/(i+2) for (i,),c in s.Poly(P,y).terms())
    M = J(L)
    family = [M,y*M,J(y*L),(y-x)*L,y*(y-x)*L]
    def det(fam):
        return s.factor(s.Matrix([[s.expand(P).coeff(y,j) for j in range(1,6)]
                                  for P in fam]).det(method="domain-ge"))
    exceptional = [P.subs(x,0) for P in family[:4]]+[(y-a)*(y-a/2)*y*(y-v)*(y-w)]
    assert det(family)==a**6*x*(x-a)/5529600
    assert det(exceptional)==-a**6*v*w/2764800
    print("actual late-start density determinants verified")


original_late_start_determinants()


# At a raw literal origin the anchored rank forces the reflected pole a=1.
H=s.Poly(-G.as_expr().subs(a,1),f)
content,H=H.primitive()
assert content==2 and H.all_coeffs()==[1332,-4312,5578,-3675,1494,-217,10]
chain=H.sturm()
assert [q.degree() for q in chain]==list(range(6,-1,-1))
plus=[int(s.sign(q.LC())) for q in chain]
minus=[z*(-1)**q.degree() for q,z in zip(chain,plus)]
assert plus==[1,1,1,-1,1,1,-1] and minus==[1,-1,1,1,1,-1,-1]
assert all(sum(x*y<0 for x,y in zip(signs,signs[1:]))==3 for signs in (plus,minus))
print("raw literal origin, a=1: exact Sturm variations 3/3, no real zero")
