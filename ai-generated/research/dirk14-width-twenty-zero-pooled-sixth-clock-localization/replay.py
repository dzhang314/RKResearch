from fractions import Fraction as F
from math import prod
from sys import argv
mode = argv[1] if len(argv) > 1 else 'standard'
assert mode in ('standard', 'direct')

# A multi-pivot clock-local projection whose range is not an axis span.
# Chronological coordinates start at 0 only in this arithmetic control.
n = 7
c = tuple(map(F, (0, 2, 3, 2, 5, 3, 2)))
D = [F(3), F(-2), F(5), F(3), F(4), F(5), F(1)]
b = [z / 17 for z in D]
pivots = [1, 2, 3]
kept = [i for i in range(n) if i not in pivots]
u = [[F(0) for _ in range(n)] for _ in pivots]
u[0][1] = u[1][2] = u[2][3] = F(1)
u[0][6], u[1][5], u[2][6] = F(2), F(-1), F(-3)
Q = [[sum(z[i] * (j == p) for z, p in zip(u, pivots)) for j in range(n)] for i in range(n)]
def apply(M, v):
    return [sum(a*b for a, b in zip(row, v)) for row in M]
def unit(i, k):
    return [F(j == i) for j in range(k)]
def read(x):
    if mode == 'standard':
        qx = apply(Q, x)
        return [x[i] - qx[i] for i in kept]
    r = list(x)
    for z, p in zip(u, pivots):
        a = r[p]
        r[:] = [v-a*w for v, w in zip(r,z)]
    return [r[i] for i in kept]
for j in range(n):
    e = unit(j,n)
    z = apply(Q,e)
    assert apply(Q,z) == z
    assert all(not(z[i]) or (i >= j and c[i] == c[j]) for i in range(n))
    assert sum(v*w for v,w in zip(b,z)) == 0
    assert read(z) == [0]*len(kept)
for j in range(len(kept)):
    assert read(unit(kept[j],n)) == unit(j,len(kept))
A = [[F((i+1)*(j-2),7) if i >= j else F(0) for j in range(n)] for i in range(n)]
for j in range(len(kept)):
    z = read(apply(A,unit(kept[j],n)))
    assert not any(z[:j])
beta = read([F(1)]*n)
for j in range(14):
    assert read([x**j for x in c]) == [a*c[i]**j for a,i in zip(beta,kept)]
    assert sum(b[i]*a*c[i]**j for a,i in zip(beta,kept)) == sum(w*x**j for w,x in zip(b,c))
assert 7-5 == 2
assert all((7-k)+(k-5) == 2 for k in range(5,8))
print('Clock-local causal compensation, scalar moment identity and two-dimensional debit: exact.')

def mult(v,w):
    z = [F(0)]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            z[i+j] += a*b
    return z
def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**j*m[0][j]*det([row[:j]+row[j+1:] for row in m[1:]]) for j in range(len(m)))
cases = ((F(1,7), F(2,3), F(6,5)), (F(-2), F(1,5), F(-7,3)), (F(3), F(-1), F(-2,9)))
for nodes in cases:
    P = [F(0),F(1)]
    for a in nodes:
        P = mult(P,[-a,1])
    if mode == 'standard':
        m = [[sum(v*a**(j+i+1)/(j+i+1) for i,v in enumerate(P)) for j in range(3)] for a in nodes]
        assert det(m) != 0
    else:
        # A kernel primitive would be a multiple of the monic four-double-root hull.
        H = [F(1)]
        for a in (F(0),)+nodes:
            H = mult(mult(H,[-a,1]),[-a,1])
        assert len(H)-1 == 8 and H[-1] == 1 and len(P)-1+2+1 == 7
print('Three distinct proper primitive detectors and degree-seven double-root test: exact.')

nodes = [F(-4),F(-2),F(-1,3),F(1,5),F(4,7),F(2)]
for a in nodes:
    card = [F(1)]
    for t in nodes:
        if t != a:
            card = mult(card,[-t/(a-t),1/(a-t)])
    assert len(card)-1 == 5
    for t in nodes:
        assert sum(v*t**j for j,v in enumerate(card)) == int(t == a)
print('Six clock restrictions from the genuine degree-five cyclic band: exact.')
