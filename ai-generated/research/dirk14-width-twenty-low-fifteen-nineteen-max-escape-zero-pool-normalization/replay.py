from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, isqrt, prod
from sys import argv

mode = argv[1] if len(argv) == 2 else 'standard'
assert mode in ('standard', 'direct')

# These finite checks accompany the exact causal and all-tree arguments in README.
assert 5 + 6 == 11 and 6 + 5 == 11 and 4 + 7 == 11
assert 5 + 8 == 6 + 7 == 13 and 3 + 8 == 4 + 7 == 11
assert 8 - 5 == 3 and (8 - 5) - 1 == 2
assert 8 - 6 + (6 - 5) == 3 and 7 - 6 + (6 - 5) == 2
assert [(n, r) for n, r in product(range(7, 11), (13, 14)) if 2*n <= r] == [(7, 14)]
assert 8 - 6 == 2 and 7 - 5 == 2 and 13 + 7 == 20
for k in range(5, 8):
    assert 3 - (k - 5) > 7 - k
print('Physical count, true grade and three-detector dimensions: exact.')

# Rational controls for chronological concentration; neither a generic inversion
# nor an exceptional zero weight is inferred from these controls.
count = 0
for a, b, z in product(map(Q, range(-3, 4)), map(Q, range(-3, 4)), (Q(1, 3), Q(-2))):
    if b == 0 or a + b == 0:
        continue
    B = a + b
    t = b / B
    x, y = b*z, -a*z
    assert a*x + b*y == 0 and x != y and t != 0
    bp = (a - (1-t)*b/t, b/t)
    qp = (Q(1) + (1-t)/t, -Q(1)/t)
    xp = (x, (1-t)*x+t*y)
    assert bp == (0, B) and sum(qp) == 0 and all(qp)
    assert xp[1] == 0 and xp[0] != xp[1]
    assert sum(w*f for w, f in zip(qp, xp)) == x-y
    defect = xp[1]**2 - ((1-t)*x*x+t*y*y)
    assert B*defect == -(a*x*x+b*y*y)
    count += 1
assert count == 72
assert [(a, b) for a in range(6, 14) for b in range(6, 14) if a+b <= 13] == [(6, 6), (6, 7), (7, 6)]
print('Causal pair concentration and surviving grade-twelve/thirteen products: 72 exact controls.')

p = 643
assert all(p % n for n in range(2, isqrt(p) + 1))
L = [(-1)**(7+j)*comb(7, j)*comb(7+j, j) for j in range(8)]
assert L == [-1, 56, -756, 4200, -11550, 16632, -12012, 3432] and L[-1] % p
def evaluate(c, x):
    v = 0
    for a in reversed(c):
        v = (v*x+a) % p
    return v

nodes = [x for x in range(p) if evaluate(L, x) == 0]
assert nodes == [69, 101, 265, 322, 379, 543, 575]
assert all(evaluate([j*L[j] for j in range(1, 8)], x) for x in nodes)
def inv(x):
    return pow(x % p, -1, p)

def multiply(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] = (r[i+j]+x*y) % p
    return r

def solve(a, b):
    n = len(b)
    m = [[v % p for v in row]+[z % p] for row, z in zip(a, b)]
    for j in range(n):
        i = next(i for i in range(j, n) if m[i][j])
        m[j], m[i] = m[i], m[j]
        s = inv(m[j][j])
        m[j] = [s*v % p for v in m[j]]
        for i in range(n):
            if i != j:
                s = m[i][j]
                m[i] = [(v-s*w) % p for v, w in zip(m[i], m[j])]
    return [row[-1] for row in m]

if mode == 'standard':
    B, mu, J = {}, {}, {}
    for t0 in nodes:
        c = [1]
        for x in nodes:
            if x != t0:
                c = multiply(c, [-x, 1])
        mu[t0] = inv(evaluate(c, t0))
        ell = [a*mu[t0] % p for a in c]
        prim = [0]+[a*inv(i+1) % p for i, a in enumerate(ell)]
        B[t0] = evaluate(prim, 1)
        J.update({(x, t0): evaluate(prim, x) for x in nodes})
else:
    V = [[pow(x, j, p) for x in nodes] for j in range(7)]
    B = dict(zip(nodes, solve(V, [inv(j+1) for j in range(7)])))
    mu = dict(zip(nodes, solve(V, [0]*6+[1])))
    J = {(x, t0): z for x in nodes for t0, z in zip(
        nodes, solve(V, [pow(x,j+1,p)*inv(j+1) % p for j in range(7)]))}
assert all(B[x] and mu[x] for x in nodes)
assert all(sum(B[x]*pow(x,j,p) for x in nodes) % p == inv(j+1) for j in range(14))
assert all(sum(mu[x]*pow(x,j,p) for x in nodes) % p == int(j==6) for j in range(7))
assert all(sum(J[x,t]*pow(t,j,p) for t in nodes) % p == pow(x,j+1,p)*inv(j+1) % p
           for x in nodes for j in range(7))
roles = list(permutations(nodes, 3))
assert len(roles) == 210
for x, y, t in roles:
    assert (J[x,t]*B[x]*mu[y]-J[y,t]*B[y]*mu[x]) % p
print('Seven-node Gauss split at 643: all 210 normalized distinct-role comparisons nonzero.')
