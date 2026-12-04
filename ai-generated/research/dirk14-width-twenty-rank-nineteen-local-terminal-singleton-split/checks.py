from fractions import Fraction as F
from itertools import permutations
import sys


def symbolic():
    import sympy as s

    d, e, v, b, a, h, w = s.symbols("d e v b a h w")
    d2 = (b + h*v)*d - v*d*d/2
    d3 = (b + h*v)*d*d - v*d**3/3
    assert s.expand(d3 - d*d2 - d**3*v/6) == 0
    e2 = b*d + h*v*e - v*e*e/2
    e3 = b*d*d + h*v*e*e - v*e**3/3
    assert s.expand(e3 - e*e2 - d*(d-e)*b - e**3*v/6) == 0
    assert s.expand(w*a**3 - w*a**3/3 - (2*w*a**3/3)) == 0

    # Eliminate the first pivot into a later coordinate with its same clock.
    y, z = s.symbols("y z")
    Y, X = s.diag(y, z, y), s.diag(z, y)
    P = s.Matrix([[0, 1, 0], [1, 0, 1]])
    E = s.Matrix([[0, 0], [1, 0], [0, 1]])
    Q = s.eye(3) - E*P
    N = s.Matrix([[a, 0, 0], [b, d, 0], [e, h, v]])
    B = P*N*E
    assert X*P == P*Y and Q*Y == Y*Q and B[0, 1] == 0
    k0, k1 = Y*N-N*Y-N*N, X*B-B*X-B*B
    correction = P*N*Q*Y-X*P*N*Q+P*N*N*Q+P*N*Q*N-P*N*Q*N*Q
    assert (k1*P-P*k0-correction).applyfunc(s.expand) == s.zeros(2, 3)


def direct():
    for d, e in permutations((-5, -2, -1, 1, 3, 4), 2):
        d, e, v = F(d), F(e), F(7, 3)
        for b, h in ((F(-7, 2), F(5, 6)), (F(0), F(-1, 4))):
            # An arbitrary origin tap disappears in both input powers.
            d2 = (b + h*v)*d - v*d*d/2
            d3 = (b + h*v)*d*d - v*d**3/3
            assert d3-d*d2 == v*d**3/6
        b = -e**3*v/(6*d*(d-e))
        h = (v*e*e/2-b*d)/(v*e)
        assert b*d + h*v*e == v*e*e/2
        assert b*d*d + h*v*e*e == v*e**3/3
        assert b != 0 and F(-2, 7)*b != 0

    # Independent integer checks of the projection correction with an
    # original repeated clock and a physically causal reinsertion map.
    P, E = [[0, 1, 0], [1, 0, 1]], [[0, 0], [1, 0], [0, 1]]
    Q, id3 = [[1, 0, 0], [0, 0, 0], [-1, 0, 0]], [[1,0,0],[0,1,0],[0,0,1]]

    def mul(a, b, *rest):
        c = [[sum(u*v for u, v in zip(r, s)) for s in zip(*b)] for r in a]
        return mul(c, *rest) if rest else c

    def add(*x):
        return [[sum(y) for y in zip(*r)] for r in zip(*x)]

    def neg(a):
        return [[-x for x in r] for r in a]

    assert add(Q,mul(E,P)) == id3
    for a,b,c,d,e,f in ((1,-2,3,4,-5,6),(0,1,0,0,2,-3)):
        N, Y, X = [[a,0,0],[b,c,0],[d,e,f]], [[5,0,0],[0,-2,0],[0,0,5]], [[-2,0],[0,5]]
        B = mul(P,N,E)
        k0 = add(mul(Y,N),neg(mul(N,Y)),neg(mul(N,N)))
        k1 = add(mul(X,B),neg(mul(B,X)),neg(mul(B,B)))
        correction = add(mul(P,N,Q,Y),neg(mul(X,P,N,Q)),mul(P,N,N,Q),
                         mul(P,N,Q,N),neg(mul(P,N,Q,N,Q)))
        assert add(mul(P,k0),correction) == mul(k1,P)


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard", "direct")
    (symbolic if mode == "standard" else direct)()
    print("shifted local defect ratio and strict second-clock tap: exact")
    print("causal projection commutator correction: exact")
