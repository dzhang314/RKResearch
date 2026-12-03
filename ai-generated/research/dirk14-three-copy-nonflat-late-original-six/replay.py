#!/usr/bin/env python3
"""Exact original scalar and marked reads for the first nonflat proper return."""
import sympy as s

Q = s.Rational
Y = s.symbols("Y")
root = s.sqrt(165)
K = s.QQ.algebraic_field(root)
a = K.convert
P = lambda f: s.Poly(f, Y, domain=K)
x = [a(0), a(Q(1, 2)), a(Q(1, 2) - root/30),
     a(Q(1, 2) + root/30), a(1)]
e = P(Y**2 - Y + Q(1, 5))
r = P(-Q(5, 6)*Y*e.as_expr())
ell = a(Q(1, 24))
J = lambda p: p.integrate()
def value(p, y):
    v = K.zero
    for c in p.rep.to_list():
        v = v*y+c
    return v
def prod(v):
    z = P(1)
    for f in v:
        z *= f
    return z
def dot(u, v):
    return sum((x*y for x, y in zip(u, v)), K.zero)
def cartes(z):
    return [prod(P(Y - K.to_sympy(t)) for j, t in enumerate(z) if j != i)
            for i in range(len(z))]
def fit(z, t):
    return sum((p.mul_ground(h/value(p, y))
                for p, h, y in zip(cartes(z), t, z)), P(0))
def row(z, t):
    return [dot(c.rep.to_list()[::-1], t)/value(c, y) for c, y in zip(cartes(z), z)]
g = [value(r, y) for y in x[:4]]
g.append(a(-Q(1, 3)))
assert g[0] == K.zero and all(g[1:])
assert g[1] == a(Q(1, 48))
assert Q(64, 5)**2 < 165 < Q(129, 10)**2
assert len(set(x)) == 5
F4 = prod(P(Y - K.to_sympy(t)) for t in x[:4])
F5 = F4*P(Y-1)
k = a(-Q(5, 24))
assert J(r) == r.mul_ground(ell)+F4.mul_ground(k)
assert F4 == P(Y*(2*Y-1)*(15*Y**2-15*Y+1)/30)
assert value(J(F5), a(1)) == K.zero
assert value(J(r), a(1)) == ell*g[4]
ps = [P(0), P(0), P(1)]
A = [[a(0)], [a(Q(1, 4)), a(Q(1, 4))]]
def scalar(i, j):
    return x[i]**(j+1)/a(j+1)+g[i]*value(ps[j], x[i])
def sratio(i, j):
    return (dot(A[i], [y**j for y in x])-x[i]**(j+1)/a(j+1))/g[i]
def gratio(i, j):
    return dot(A[i], [h*y**j for y, h in zip(x, g)])/g[i]
A.append(row(x[:3], [scalar(2, j) for j in range(3)]))
ps.append(fit(x[1:3], [sratio(i, 3) for i in (1, 2)]))
A.append(row(x[:4], [scalar(3, j) for j in range(4)]))
ps.append(fit(x[1:4], [sratio(i, 4) for i in (1, 2, 3)]))
H = P(K.to_sympy(ell)) + sum(
    (p.mul_ground(r.rep.nth(j)) for j, p in enumerate(ps)), P(0))
S0 = fit(x[1:4], [gratio(i, 1) for i in (1, 2, 3)])

P4 = sum((p.mul_ground(F4.rep.nth(j)) for j, p in enumerate(ps)), P(0))
assert value(P4, a(1)) == ell**2/k
assert value(J(F4), a(1)) == -g[4]*value(P4, a(1))
A.append(row(x[:4], [scalar(4, j) for j in range(4)])+[K.zero])
ps.append(fit(x[1:5], [sratio(i, 5) for i in (1, 2, 3, 4)]))
Q2 = fit(x[1:5], [gratio(i, 2) for i in (1, 2, 3, 4)])
assert [p.degree() for p in ps[2:]] == [0, 1, 2, 3]
assert H.degree() <= 1 and S0.degree() <= 2 and Q2.degree() <= 3
r_g = fit(x, g)
assert r_g == J(r).mul_ground(K.one/ell)
assert all(value(J((r_g*P(Y**j)).rem(F5)), a(1)) == K.zero for j in range(3))
print("Five genuine scalar-donor labels in Q(sqrt(165)); exact separated zero-self fifth, g5=-1/3.")

x.append(a(1))
g.append(a(Q(1, 3)))
A.append(row(x[:5], [scalar(5, j) for j in range(5)])+[K.zero])
assert g[4] != g[5] and not A[4][4] and not A[5][5]
assert (dot(A[4], [y*y for y in x])-dot(A[5], [y*y for y in x])) == g[4]-g[5]
w = list(map(a, [2, 3, -4, 5, Q(1, 4), Q(3, 4)]))
assert all(w) and w[4]+w[5] == K.one and w[4]*g[4]+w[5]*g[5] == a(Q(1, 6))
M = [[w[i]*v/w[j] for j, v in enumerate(d)] for i, d in enumerate(A)]
c = 0
for i, d in enumerate(M):
    assert len(d) == i+1
    for j in range(6):
        assert dot(d, [b*x0**j for b, x0 in zip(w, x)]) == w[i]*scalar(i, j)
        c += 1
    for j, p in enumerate((H, S0, Q2)):
        assert dot(d, [b*h*x0**j for b, h, x0 in zip(w, g, x)]) == w[i]*g[i]*value(p, x[i])
        c += 1
assert c == 54
print("Six literal reverse rows, both repeat weights and their pool live, unequal g shares and zero selves.")
print("54 exact original signed scalar/marked comparisons; no scalar quadrature or later row asserted.")
