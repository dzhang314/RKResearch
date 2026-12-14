"""Exact scalar affine defect of the five-stage ERK witness (SymPy)."""
from sympy import Matrix, Rational as Q, expand, ones, symbols

A = Matrix([[0, 0, 0, 0, 0], [1, 0, 0, 0, 0],
            [Q(1, 4), Q(1, 4), 0, 0, 0],
            [Q(23, 125), Q(-22, 125), Q(24, 125), 0, 0],
            [0, Q(6, 25), Q(4, 25), Q(1, 5), 0]])
b = Matrix([[Q(1, 36), Q(11, 96), Q(-4, 9), Q(125, 288), Q(125, 144)]])
one = ones(5, 1)
c = A * one
a, g = symbols("a0:5"), symbols("g0:5")
y0 = symbols("y0")

# Compute exact Taylor coefficients from y' = a(t)y+g(t).
exact = [y0]
for n in range(1, 6):
    exact.append(expand((g[n-1] + sum(a[k] * exact[n-1-k] for k in range(n))) / n))

# Compute the stage derivatives at each power of h directly from the tableau.
k = []
for n in range(5):
    k.append(Matrix([expand(c[i]**n * (a[n]*y0 + g[n]) + sum(
        a[j] * c[i]**j * (A * k[n-1-j])[i] for j in range(n))) for i in range(5)]))
residual = [expand((b*k[n-1])[0] - exact[n]) for n in range(1, 6)]
e5 = ((a[0]**2+a[1])*g[2] - (a[0]*a[1]+a[2])*g[1] + (a[1]**2-a[0]*a[2])*g[0])/60
assert residual[:4] == [0]*4 and expand(residual[4]-e5) == 0
assert all(x.subs(dict.fromkeys(g, 0)) == 0 for x in residual)
forcing = {**dict.fromkeys(a+g, 0), a[1]: 1, g[2]: 1, y0: 0}
assert (b*k[4])[0].subs(forcing) == Q(1, 12) and exact[5].subs(forcing) == Q(1, 15)
assert (b*A**5*one)[0] == 0
# Ordinary order 4: enumerate rooted trees recursively without using the ODE audit.
def trees(n, min_size=1):
    if n == 0:
        yield ()
    for size in range(min_size, n+1):
        for t in trees(size-1):
            for tail in trees(n-size, size):
                yield (t,)+tail

def profile(t):
    v = one
    for child in t:
        v = v.multiply_elementwise(A * profile(child))
    return v

def order(t):
    return 1+sum(map(order, t))

def density(t):
    from math import prod
    return order(t)*prod(map(density, t))

for n in range(1, 5):
    for t in trees(n-1):
        assert density(t)*(b*profile(t))[0] == 1
print("Verified: homogeneous order 5; ordinary and scalar affine order 4.")
