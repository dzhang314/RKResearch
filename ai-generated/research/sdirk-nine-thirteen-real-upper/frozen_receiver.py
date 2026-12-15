#!/usr/bin/env python3
"""Exact F193 rank certificate for one frozen order-nine seed's pure +3 lift."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json
import sys

p, q, z = 193, 143, 172
raw = gzip.decompress(Path(sys.argv[1]).read_bytes())
assert sha256(raw).hexdigest() == '824794a915237949399e5a13d270235c8a8bb07c18bb674e612da890115dda40'
data = json.loads(raw)


def full_trace(data):
    from functools import reduce
    from math import comb, gcd, lcm
    D8,C3=data['field']
    U=[]
    for j,x in enumerate(D8):
        a,b=divmod(7*x,7**j)
        assert not b
        U.append(a)
    assert U[-1]==C3[-1]==1
    class F:
        __slots__=('v','d')
        def __init__(self,v,d=1):
            if isinstance(v,int):v=[v]+[0]*23
            if d<0:v=[-a for a in v];d=-d
            g=reduce(gcd,v,d)
            self.v=tuple(a//g for a in v);self.d=d//g
        def __bool__(self):return any(self.v)
        def __neg__(self):return F([-a for a in self.v],self.d)
        def __add__(self,o):
            if isinstance(o,int):o=F(o)
            g=gcd(self.d,o.d);a=o.d//g;b=self.d//g
            return F([a*x+b*y for x,y in zip(self.v,o.v)],self.d*a)
        __radd__=__add__
        def __sub__(self,o):return self+-o
        def __mul__(self,o):
            if isinstance(o,int):return F([a*o for a in self.v],self.d)
            v=[(i%8,i//8,x)for i,x in enumerate(self.v)if x]
            w=[(i%8,i//8,x)for i,x in enumerate(o.v)if x]
            t=[[0]*15 for _ in range(5)]
            for i,j,x in v:
                for k,r,y in w:t[j+r][i+k]+=x*y
            for j in range(4,2,-1):
                for k in range(3):
                    for i,x in enumerate(t[j]):t[j-3+k][i]-=C3[k]*x
            for j in range(3):
                for i in range(14,7,-1):
                    for k in range(8):t[j][i-8+k]-=U[k]*t[j][i]
            return F([x for r in t[:3]for x in r[:8]],self.d*o.d)
        __rmul__=__mul__
    def read(a):
        d=lcm(*(v[0]*7**(len(v)-2)for v in a if len(v)>1))
        return F([(v[j+1]*d//(v[0]*7**j) if j<len(v)-1 else 0)for v in a for j in range(8)],d)
    A=[list(map(read,row))for row in data['N']]
    bs=[list(map(read,b))for b in data['clock_blocks']]
    assert list(map(len,bs)) == [1,2,2,1,2,2,2,1]
    one=F(1);nil=F(0)
    x=[t for b in bs for t in ([b[0]+1]if len(b)==1 else [one,one])]
    def prod(v,w):
        i=0;ret=[]
        for block in bs:
            if len(block)==1:ret.append(v[i]*w[i])
            else:
                P,S=block;a,b=v[i:i+2];c,d=w[i:i+2];e=b*d
                ret += [a*c-P*e,a*d+b*c+S*e]
            i+=len(block)
        return ret
    def action(v):
        return [v[i]+sum((a*b for a,b in zip(row,v)if a and b),nil) for i,row in enumerate(A)]
    assert not any(a-b for a,b in zip(x,action([t for b in bs for t in ([one]if len(b)==1 else [one,nil])])))
    x2=prod(x,x);x3=prod(x,x2)
    D2=[2*a-b for a,b in zip(action(x),x2)]
    D3=[3*a-b for a,b in zip(action(x2),x3)]
    assert [i+1 for i,a in enumerate(D2) if a] == [1]
    assert [i+1 for i,a in enumerate(D3) if a] == [1,3,6]
    # In the first physical pair D3 is a nonzero multiple of h.
    # Distinct roots of h²-Sh+P are nonzero when P != 0.
    P,S=bs[1]
    assert P and S*S-4*P
    s0,s1=bs[0][0],bs[3][0]
    assert s1-s0 and all(v*v-S*v+P for v in (s0,s1))
    print('D2 only at old row 1; D3 nonzero at old rows 2, 3 and 6, zero off 1, 2, 3, 6')
    powers=[[t for b in bs for t in ([one]if len(b)==1 else [one,nil])],x,x2,x3]
    for j in range(3,5):powers.append(prod(x,powers[-1]))
    D4=[4*a-b for a,b in zip(action(powers[3]),powers[4])]
    D4X=prod(x,D4)
    T=F([2,1]+[0]*22)
    Tp=[one]
    for i in range(5):Tp.append(Tp[-1]*T)
    def leg(m):
        coef=[(-1)**(m-j)*comb(m,j)*comb(m+j,j)*Tp[m-j] for j in range(m+1)]
        return [sum((a*b for a,b in zip(coef,col)),nil) for col in zip(*powers[:m+1])]
    L4,L5=leg(4),leg(5)
    chosen=[i for i in range(13) if i not in (0,1,2,5)]
    test=[[D4[i],L4[i],L5[i],D4X[i]]for i in chosen]
    def det(a,b,c): # columns, length 3
        return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    mat=[test[i]for i in (0,1,2)]
    a,b,c,d=map(list,zip(*mat))
    dem=det(a,b,c)
    assert dem, 'chosen 3x3 minor degenerate'
    u,v,w=det(d,b,c),det(a,d,c),det(a,b,d)
    assert v, 'Legendre4 coefficient vanishes'
    for j,(a,b,c,d) in enumerate(test):
        assert not (dem*d-u*a-v*b-w*c), ('rational graph fails old place',chosen[j]+1)
    print('nine old rows: exact (x-eta)D4 = alpha J4 + beta J5 with alpha nonzero')

if sys.argv[2:] == ['--full-trace']:
    full_trace(data)
    raise SystemExit


def horner(xs, t):
    out = 0
    for x in reversed(xs):
        out = (out*t+x) % p
    return out


D8, C3 = data['field']
assert not horner(D8, q) and not horner(C3, z)
def read(A):
    return horner([horner(a[1:], q)*pow(a[0], -1, p) % p for a in A], z)


blocks = [list(map(read, b)) for b in data['clock_blocks']]
assert list(map(len, blocks)) == [1, 2, 2, 1, 2, 2, 2, 1]
N = [list(map(read, row)) for row in data['N']]
n = 13
assert len(N) == n and all(len(row) == n for row in N)
assert (7*q+2) % p
assert all(len(b) == 1 or (b[1]**2-4*b[0]) % p for b in blocks)


def unit():
    return [a for b in blocks for a in ([1] if len(b) == 1 else [1, 0])]


def act(v):  # A/gamma = I+N
    return [(v[i]+dot(row, v)) % p for i, row in enumerate(N)]


def product(u, v):
    out, i = [], 0
    for b in blocks:
        if len(b) == 1:
            out += [u[i]*v[i] % p]
        else:
            P, S = b
            a, b0 = u[i:i+2]
            c, d = v[i:i+2]
            out += [(a*c-P*b0*d) % p, (a*d+b0*c+S*b0*d) % p]
        i += len(b)
    return out


def dot(u, v):
    return sum(a*b for a, b in zip(u, v)) % p


def addrow(rows, v):
    for j, row in rows.items():
        v = [(a-v[j]*b) % p for a, b in zip(v, row)]
    j = next((j for j, a in enumerate(v) if a), None)
    if j is None:
        return
    rows[j] = [a*pow(v[j], -1, p) % p for a in v]


x = act(unit())
assert x == [a for b in blocks for a in ([(1+b[0]) % p] if len(b) == 1 else [1, 1])]
powers = [unit()]
for k in range(9):
    powers.append(product(x, powers[-1]))
D = {j: [(j*a-b) % p for a, b in zip(act(powers[j-1]), powers[j])]
     for j in (2, 3, 4)}
tests = ([D[2]] + [product(D[3], powers[i]) for i in range(3)]
         + [product(D[4], powers[i]) for i in range(6)]
         + [product(D[4], D[4])])
rows = {}
for v in tests:
    addrow(rows, v)
assert len(rows) == 11
basis = []
for j in range(n):
    if j not in rows:
        u = [int(i == j) for i in range(n)]
        for k, row in reversed(rows.items()):
            u[k] = -dot(u, row) % p
        assert all(not dot(u, v) for v in tests)
        basis.append(u)
assert len(basis) == 2
print('11 independent C(4) identities on the frozen thirteen; old-weight plane dimension 2')

# Residual moment (coefficient of the target mass m, old weights a,b).
M = [((7*q+2)**i*pow(i+1, -1, p) % p,
      -dot(basis[0], f) % p, -dot(basis[1], f) % p)
     for i, f in enumerate(powers)]
monomials = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
exponents = {key: j for j, key in enumerate(monomials)}
perms = [(pi, (-1)**sum(pi[i] > pi[j] for j in range(4) for i in range(j)))
         for pi in permutations(range(4))]
rows = {}
for I in combinations(range(5), 4):
    for J in combinations(range(6), 4):
        v = [0]*len(monomials)
        for pi, s in perms:
            coeff = {(0, 0, 0): s}
            for i, j in zip(I, pi):
                out = {}
                for e, b in coeff.items():
                    for k, a in enumerate(M[i+J[j]]):
                        t = tuple(x+(k == l) for l, x in enumerate(e))
                        out[t] = (out.get(t, 0)+a*b) % p
                coeff = out
            for e, b in coeff.items():
                k = exponents[e]
                v[k] = (v[k]+b) % p
        addrow(rows, v)
assert len(rows) == len(monomials) == 15
print('4x4 residual-moment minors span all 15 ternary quartics; no <=3-node residual')
