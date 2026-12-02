"""The exact newest-head factors over fixed triples and both actual late orders."""

from itertools import permutations
from math import isqrt, prod

import sympy as s


def polys(w, z):
    td = w**3*(z-w)*(2*w*z-3*w-4*z+5)
    tn = -(z-1)*(-5*w*w+4*w*z+3*w-2*z)
    return (td, tn, w**4*(z-w),
            2*w**3*z+w**3-6*w*w*z+w*w+2*w*z, z-1)


a, w, z, v, t = s.symbols("a w z v t")
one = s.Integer(1)


def j(x, c):
    return x*x*(x/3-c/2)


def p(x, c):
    return x*(x-c)


def jb(x):
    return x*x*(x*x/4-(w+1)*x/3+w/2)


def jc(x):
    return x**3*(x*x/5-(w+1)*x/4+w/3)


td, tn, h2, h1, h0 = polys(w, z)
H = h2*t*t+h1*t+h0
dz = 3*z*z-4*(w+1)*z+6*w
jq = (w-z)*(jb(z)*jc(one)-jc(z)*jb(one)) + t*(z-1)*(jb(z)*jc(w)-jc(z)*jb(w))
assert s.cancel(s.factor(jq)-z*z*(z-w)*(z-1)*(td*t-tn)/120) == 0
assert s.cancel(s.factor(jb(one)*jc(w)-jc(one)*jb(w)) + w**3*(w-1)**3/120) == 0
assert s.cancel(s.factor(tn*w**3*(2-w)-(2*w-1)*td)
                + w**3*(w-1)*((w*w-4*w+1)*z+w*w+w)) == 0

R = s.factor(t*(w-v)/(1-v))
Rz = s.factor((z-v)*(jb(one)*(w-z)+t*jb(w)*(z-1))/((w-1)*jb(z)*(1-v)))
L = s.factor((jb(one)-t*jb(w))/((w-1)*(a-w)*(1-v)))


def Lq(x):
    return (-j(one, one)*(w-x)-R*j(w, one)*(x-1))/(w-1)+L*(x-1)*(x-w)


n21 = s.factor((R*j(w, a)-j(one, a))/p(one, a))
n32 = s.factor(Lq(v)/(R*p(w, one)))
n31 = s.factor((-j(one, a)-R*p(w, a)*n32)/p(one, a))
tau = s.factor((w-1)*n32/((v-1)*(v-w)))
G2 = (n31+n32)/((v-1)*(v-w))-n21/((w-1)*(v-w))
Gz = s.factor((z-1)*(n21/(w-1)+G2*(z-w)))
n42 = s.factor((Rz*j(z, one)+Lq(z))/(R*p(w, one)))
n41 = s.factor((Rz*j(z, a)-j(one, a)-R*p(w, a)*n42)/p(one, a))
n43 = Gz-n41-n42
defect = s.factor((w-1)*n42+(v-1)*n43-tau*(z-1)*(z-w))
assert s.cancel(defect+(z-v)*(z-w)*(z-1)*H/(2*t*w*(w-1)**2*dz)) == 0
print("EXACT: the independent fixed-triple linear and quadratic factors")


def d(x):
    return ((((132*x - 330)*x + 300)*x - 120)*x + 20)*x - 1


def check(q, expected):
    assert 132 % q and all(q % i for i in range(2, isqrt(q)+1))
    roots = [x for x in range(q) if d(x) % q == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(d(1-x) % q == 0 for x in roots)
    data = []
    for U,W,Z in permutations(roots,3):
        w,z = W*pow(U,-1,q)%q, Z*pow(U,-1,q)%q
        td,tn,h2,h1,h0 = polys(w,z)
        case = ((3*z*z-4*(w+1)*z+6*w)%q,
                ((w*w-4*w+1)*z+w*w+w)%q,
                (h2*tn*tn+h1*tn*td+h0*td*td)%q)
        assert all(case)
        data.append(case)
    assert len(data) == 60
    out = tuple(prod(items)%q for items in zip(*data))
    assert out == expected
    print(f"EXACT: {q}, 60 ordered distinct triples, products {out}")


check(113, (106,112,112))
check(479, (198,400,33))
check(491, (396,441,178))
