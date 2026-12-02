"""Exact factorizations and padded resultant for the two true scalar gates."""

from itertools import permutations
from math import isqrt, prod

import sympy as s


a, w, z, v = s.symbols("a w z v")
one = s.Integer(1)


def JQ(x):
    return x**2*(x/3-one/2)


def JS(x):
    return x**2*(x/3-a/2)


def Q(x):
    return x*(x-1)


def S(x):
    return x*(x-a)


def JP(x):
    return x**2*(x**2/4-(a+1)*x/3+a/2)


def JXP(x):
    return x**3*(x**2/5-(a+1)*x/4+a/3)


theta = JXP(one)/JP(one)
ell = s.factor((JQ(w)*JP(one)-JQ(one)*JP(w))/((w-1)*JP(one)*JP(w)))
b = JQ(one)/JP(one)
k = (JXP(w)-theta*JP(w))/((w-1)*JP(w))
D1 = s.factor(JP(z)-(w-a)*JQ(z))
D2 = JXP(z)-w*JP(z)
T1 = s.factor(1-(w-a)*(ell*(z-1)+b))
T2 = k*(z-1)-(w-theta)
Dw = 3*w*w-4*(a+1)*w+6*a
Dz = 3*z*z-4*(w+1)*z+6*w


def coeffs(w, z):
    return (16*w*w*z-14*w*w-12*w*z*z-8*w*z+18*w+12*z*z-12*z,
            -15*w**3*z+15*w**3+12*w*w*z*z+4*w*w*z-17*w*w-12*w*z*z+13*w*z,
            8*(z-w), -4*w*w*z+10*w*w-2*w-4*z,
            3*w**3*z-3*w**3-4*w*w*z+w*w+3*w*z)


Al, Bl, N2, N1, N0 = coeffs(w, z)
N = N2*a*a+N1*a+N0
assert s.cancel(s.factor(T1*D2-T2*D1)
                + z*z*(z-w)*(z-1)*(Al*a+Bl)/(10*(2*a-1)*Dw)) == 0
assert s.cancel(D1-z*z*Dz/12) == 0

R = s.factor(JP(one)*(w-v)/(JP(w)*(1-v)))
lam = -JP(one)/(1-v)
L = s.factor(lam*ell)
Rz = s.factor(-lam*(z-v)*T1/D1)
nw = s.factor((Rz*JQ(z)+lam*(z-v)*(ell*(z-1)+b))/(R*Q(w)))
nm = s.factor((Rz*JS(z)-JS(one)-R*S(w)*nw)/S(one))
gv = -JS(one)/(1-a)
base_w = (R*JS(w)-JS(one))/S(one)
for G2, tau in (
    (-a*a*L/((a-1)*(2-3*a)), (3*a-2*w)*(2*a-1)/((3*a-2)*Dw)),
    (-a*(2*a-3)*L/(a-1), -(a*w-3*a+w)/Dw),
):
    def G(x):
        return (x-1)*(gv/(v-1)+G2*(x-v))
    assert s.cancel(s.factor((v-1)*(G(w)-base_w)/((w-1)*(w-v))) - tau) == 0
    defect = s.factor((w-1)*nw+(v-1)*(G(z)-nm-nw)-tau*(z-1)*(z-v))
    expected = -3*(z-v)*(z-w)*(z-1)*N/(2*(2*a-1)*Dw*Dz)
    assert s.cancel(defect-expected) == 0
print("EXACT: independent affine and quadratic factors in both orders")


def d(x):
    return ((((132*x - 330)*x + 300)*x - 120)*x + 20)*x - 1


def check(p, expected):
    assert 132 % p and all(p % i for i in range(2, isqrt(p)+1))
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(d(1-x) % p == 0 for x in roots)
    data = []
    for U, W, Z in permutations(roots, 3):
        w, z = W*pow(U,-1,p) % p, Z*pow(U,-1,p) % p
        A, B, N2, N1, N0 = coeffs(w, z)
        case = ((3*z*z-4*(w+1)*z+6*w) % p,
                (N2*B*B-N1*A*B+N0*A*A) % p)
        assert all(case)
        data.append(case)
    assert len(data) == 60
    result = tuple(prod(values) % p for values in zip(*data))
    assert result == expected
    print(f"EXACT: {p}, 60 ordered distinct fixed triples, guard/resultant {result}")


check(181, (43, 16))
check(479, (198, 220))
check(491, (396, 3))
