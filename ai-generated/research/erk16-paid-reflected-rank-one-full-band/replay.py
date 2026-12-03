#!/usr/bin/env python3
"""Exact base-ring norms for the original three- and four-clock stops.

Requires python-flint. The finite free tower and its scalar justification
are stated in README.md. All counts are over actual labelled clock
patterns, not weighted pools.
"""
from hashlib import sha256
from itertools import permutations, product
from math import gcd

from flint import fmpq as F, fmpq_mat as Matrix, fmpq_poly as P

ZERO = P()
ONE = P([1])
t = P([0, 1])
A, B, C = F(-7, 5), F(7, 13), F(-7, 143)
cub = P([C, B, A, 1])
q0, q1 = t*t + A*t + B, t + A
rzero = (ZERO, ZERO)
rone = (ONE, ZERO)
rts = ((t, ZERO), (ZERO, ONE), (-q1, -ONE))
primes = (2, 3, 5, 7, 11, 13)

def ra(x, y):
    return (x[0]+y[0], x[1]+y[1])

def rs(x, k):
    return (x[0]*k, x[1]*k)

def rm(x, y):
    if x == rzero or y == rzero:
        return rzero
    a,b=x
    c,d=y
    bd=(b*d)%cub
    return ((a*c-bd*q0)%cub, (a*d+b*c-bd*q1)%cub)

def root_product(mask):
    v=rone
    for k in range(3):
        if mask & (1 << k):
            v=rm(v,rts[k])
    return v

rtab=[root_product(k) for k in range(8)]

class E:
    """Sparse sum of the eight square-root monomials over the cubic-quadratic base."""
    __slots__=('rows',)

    def __init__(self, a=0, rows=None):
        self.rows=({0:(P([a]), ZERO)} if a else {}) if rows is None else {
            k:v for k,v in rows.items() if v!=rzero}

    def __add__(self, other):
        if not isinstance(other,E):
            other=E(other)
        out=self.rows.copy()
        for k,v in other.rows.items():
            out[k]=ra(out.get(k,rzero),v)
        return E(rows=out)

    __radd__=__add__

    def __neg__(self):
        return E(rows={k:rs(v,-1) for k,v in self.rows.items()})

    def __sub__(self,other):
        return self+-other

    def __rsub__(self,other):
        return (-self)+other

    def __mul__(self,other):
        if not isinstance(other,E):
            return E(rows={k:rs(v,other) for k,v in self.rows.items()})
        out={}
        for a,x in self.rows.items():
            for b,y in other.rows.items():
                r=rm(x,y)
                if a&b:
                    r=rm(r,rtab[a&b])
                k=a^b
                out[k]=ra(out.get(k,rzero),r)
        return E(rows=out)

    __rmul__=__mul__

    def norm(self):
        x=self
        for k in (4,2,1):
            x=x*E(rows={j:rs(v,-1) if j&k else v for j,v in x.rows.items()})
            assert not any(j&k for j in x.rows)
        a,b=x.rows.get(0,rzero)
        val=(a*a-q1*a*b+q0*b*b)%cub
        return cub.resultant(val)

    def matrix_norm(self):
        """Cross-check the tower by the direct 48 by 48 multiplication determinant."""
        def coefficients(z):
            return [Pj[i] for k in range(8) for Pj in z.rows.get(k, rzero)
                    for i in range(3)]
        columns = [
            coefficients(self * E(rows={k: (t**i, ZERO) if j == 0 else (ZERO, t**i)}))
            for k in range(8) for j in range(2) for i in range(3)]
        return Matrix(48, 48, [columns[j][i] for i in range(48) for j in range(48)]).det()

def strip(n):
    n=abs(int(n))
    if n:
        for p in primes:
            while n%p==0:
                n//=p
    return n

u=[E(rows={1<<k:rone}) for k in range(3)]
xx={0:E(F(1,2)), 4:E(1)}
for k,a in enumerate(u,1):
    xx[k]=(1+a)*F(1,2)
    xx[-k]=(1-a)*F(1,2)
xpow={i:[E(1)] for i in xx}
for i in xpow:
    for n in range(1,10):
        xpow[i].append(xpow[i][-1]*xx[i])

def pmul(a,b):
    out=[E() for _ in range(len(a)+len(b)-1)]
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):
            out[i+j]=out[i+j]+ai*bj
    return out

def prim(a,i):
    return sum((c*xpow[i][k+1]*F(1,k+1) for k,c in enumerate(a)), E())

markers = (0, 1, -1, 2, -2, 3, -3)
transforms = []
for perm in permutations((1,2,3)):
    for signs in product((1,-1), repeat=3):
        mapping = {0:0}
        for j,(p,s) in enumerate(zip(perm,signs),1):
            mapping[j]=p*s
            mapping[-j]=-p*s
        transforms.append(mapping)
assert len({tuple(m[j] for j in markers) for m in transforms}) == 48

def representatives(width):
    all_labels = tuple(permutations(markers, width))
    universe, seen = set(all_labels), set()
    for s in all_labels:
        if s in seen:
            continue
        orbit = {tuple(m[j] for j in s) for m in transforms}
        assert s in orbit and orbit <= universe and not (orbit & seen)
        seen.update(orbit)
        yield s,len(orbit)
    assert seen == universe

def verify_roots():
    """Check the individual degree-seven root model as a product in the tower."""
    poly = [E(1)]
    for i in markers:
        poly = pmul(poly, [-xx[i], E(1)])
    X = P([0, 1])
    D = (2*X-1)*P([1,-33,319,-1287,2431,-2145,715])/1430
    assert [c.rows for c in poly] == [E(D[i]).rows for i in range(8)]

def norms(seq, origin, marks, audit):
    last = seq[-1]
    poly = [E(1)]
    missing = [j for j in markers if j not in seq]
    if not origin:
        missing.append(4)                 # 4 denotes the literal field element 1
    for j in missing:
        poly = pmul(poly, [-xx[j], E(1)])
    assert len(poly) == 9-marks
    last_first = pmul(poly, [0, 1])
    last_second = pmul(poly, [0, 0, 1])
    if marks == 3:
        vals = [prim(last_first,last), prim(last_second,last)]
    else:
        previous = seq[-2]
        masked = pmul(poly, [0, -xx[last], 1])
        # In each pair the second column is the same stopped integral
        # with Q_0 multiplied by X.
        def pair(p, z):
            return prim(p,z), prim([E()]+p,z)
        a,b = pair(last_first,last)
        c,d = pair(last_second,last)
        e,f = pair(masked,previous)
        vals = [a*d-b*c, a*f-b*e]
    exact = [a.norm() for a in vals]
    if audit:
        assert exact == [a.matrix_norm() for a in vals]
    for a in exact:
        assert strip(a.denom()) == 1
    return exact

def run():
    verify_roots()
    # For v=3 the two read polynomials depend only on the set and its
    # latest label, so ordered distinct labels deliberately overcount
    # repeat chronologies without assuming those chronologies distinct.
    for name,n,marks,origin,orbits,total in (
        ('three-origin',2,3,True,4,42),
        ('three-exterior',3,3,False,10,210),
        ('four-origin',3,4,True,10,210),
        ('four-exterior',4,4,False,25,840),
    ):
        count = covered = 0
        for i,(seq,size) in enumerate(representatives(n)):
            exact = norms(seq,origin,marks,i==0)
            a,b = (strip(q.numer()) for q in exact)
            assert a and b and gcd(a,b) == 1
            digest = sha256('|'.join(map(str,exact)).encode()).hexdigest()
            print(name,seq,'orbit',size,'digits',len(str(a)),len(str(b)),
                  'gcd 1; exact pair sha256',digest)
            count += 1
            covered += size
        assert (count,covered) == (orbits,total)
        print(name,'orbits',count,'covered',covered,'matrix norm cross-check PASS')

if __name__ == '__main__':
    run()
