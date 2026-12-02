"""Fixed field-safe scalar tests for the length-two forward rule."""
from itertools import combinations
from math import prod

p = 181
D = (-1, 20, -120, 300, -330, 132)  # ascending powers


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % p
    return value


def derivative(coefficients):
    return [coefficient * i % p
            for i, coefficient in enumerate(coefficients) if i]


def integrate(coefficients):
    return [0] + [coefficient * pow(i + 1, -1, p) % p
                  for i, coefficient in enumerate(coefficients)]


def scale(coefficients, a):
    return [a * coefficient % p for coefficient in coefficients]


def omit(a):
    quotient = [0] * 5
    quotient[-1] = D[-1] % p
    for i in range(3, -1, -1):
        quotient[i] = (D[i + 1] + a * quotient[i + 1]) % p
    assert (D[0] + a * quotient[0]) % p == 0
    return quotient


def dot(u, v):
    return sum(a * b for a, b in zip(u, v)) % p


def product(xs):
    return prod(xs) % p


def nonproportional(u, v):
    return next(((u[i] * v[j] - u[j] * v[i]) % p
                 for i, j in combinations(range(5), 2)
                 if (u[i] * v[j] - u[j] * v[i]) % p), 0)


roots = [a for a in range(p) if evaluate(D, a) == 0]
assert roots == [52, 81, 91, 101, 130] and D[-1] % p != 0
derivatives = {a: evaluate(derivative(D), a) for a in roots}
assert all(a not in (0, 1) and derivatives[a] for a in roots)
jcols, hcols = [], []
rows = []
for a in roots:
    q = omit(a)
    jcols.append(integrate(scale([0] + q, pow(a * derivatives[a], -1, p))))
    hcols.append(derivative(scale([0, 0] + q, pow(a*a*derivatives[a], -1, p))))
    om = integrate([0] + q)
    rows.append((a, evaluate(om, a), evaluate(om, 1)))
assert all(v and w for _, v, w in rows)
Jm = [[evaluate(f, x) for f in jcols] for x in roots]
Hm = [[evaluate(f, x) for f in hcols] for x in roots]
assert all(dot(r, c) == (i == j)
           for i, r in enumerate(Hm) for j, c in enumerate(zip(*Jm)))
j_entries = [e for row in Jm for e in row]
assert len(j_entries) == 25 and all(j_entries)


def z0(j):
    return [pow(x, j, p) for x in roots]


def z1(d):
    return [x*x*derivatives[x] * pow(x-1, -d, p) % p for x in roots]


switch = []
profiles = [z0(j) for j in range(1, 5)] + [z1(d) for d in range(3)]
for gamma in roots:
    others = [i for i, x in enumerate(roots) if x != gamma]
    i, j, k = others[:3]
    for z in profiles:
        value = [dot(row, z) * pow(u, -1, p) % p for row, u in zip(Hm, z)]
        switch.append(((value[j]-value[i])*(roots[k]-roots[i])
                       - (value[k]-value[i])*(roots[j]-roots[i])) % p)
assert len(switch) == 35 and all(switch)

flags = [nonproportional(z0(j+1), z1(d))
         for j in range(1, 5) for d in range(3)]
flags += [nonproportional([(x-1)*v % p for x, v in zip(roots, z1(d))], z0(j))
          for d in range(4) for j in range(1, 5)]
assert len(flags) == 28 and all(flags)
print("prime", p, "roots", *roots)
print("inverse", "yes")
for a, ja, j1 in rows:
    print("omitted", a, ja, j1)
print("integral", len(j_entries), product(j_entries))
print("switch", len(switch), product(switch))
print("consecutive normal", len(flags), product(flags))
