from fractions import Fraction as F
from itertools import permutations
import sys


def origin_fixtures():
    # The oldest raw origin pivot is eliminated into the other origins.
    # There are signed fixtures with projected weights cancelling, or not.
    u = (F(1), F(1), F(-2))
    project = lambda v: (v[1]-v[0],v[2]+2*v[0])
    assert project(u) == (0,0) and sum(u) == 0
    for b in ((3,3,-5), (3,-2,5), (2,2,-4)):
        b = tuple(map(F,b))
        for s in (F(2,3),F(-4,5)):
            alpha = tuple((w-v)/s for w,v in zip(b,u))
            w, h = project(b), project(alpha)
            assert w == tuple(s*x for x in h)
            assert all((w[i]==0)==(h[i]==0) for i in range(2))
    # Zero coupling: the complete local ordinary weight block is in K.
    assert project(tuple(F(-5,2)*x for x in u)) == (0,0)


def symbolic():
    import sympy as s
    x, a, b = s.symbols("x a b")
    p = x * (x-a) * (x-b)
    j = s.integrate(p,x)
    assert s.expand(j.subs(x,a) - a**3*(2*b-a)/12) == 0
    assert s.expand(j.subs(x,b) - b**3*(2*a-b)/12) == 0
    assert s.det(s.Matrix([[-1,2],[2,-1]])) == -3


def direct():
    for a,b in permutations((-9,-4,-1,1,2,5,8),2):
        p = [0, a*b, -a-b, 1]
        ja, jb = (sum(F(c*z**(n+1),n+1) for n,c in enumerate(p)) for z in (a,b))
        assert ja == F(a**3*(2*b-a),12)
        assert jb == F(b**3*(2*a-b),12)
        assert ja or jb


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard", "direct")
    (symbolic if mode=="standard" else direct)()
    origin_fixtures()
    print("anchored cubic: the two nonzero proper primitive conditions are incompatible")
    print("same-clock calibration: zero coupling removes origin; nonzero coupling preserves head/weight ratio")
