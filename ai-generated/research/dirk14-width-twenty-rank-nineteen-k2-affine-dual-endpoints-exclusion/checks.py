from fractions import Fraction as F
from itertools import product
import sys


def symbolic():
    import sympy as s
    x,l0,l1,w1,w2,u,z=s.symbols("x l0 l1 w1 w2 u z")
    L=l0+l1*x
    reflected=s.Poly(s.expand(L.subs(x,1-x)),x)
    assert reflected.nth(0)==l0+l1 and reflected.nth(1)==-l1
    assert s.Matrix([[1,0],[1,1]]).det()==1
    assert s.solve([L.subs(x,0),reflected.nth(0)],(l0,l1))=={l0:0,l1:0}
    # Actual local weighted projection and calibration on one fibre.
    P=s.Matrix([[1,1,0],[0,0,1]])
    low=s.Matrix([u,-u,0])
    h=s.Matrix([w1,w2,0])
    assert P*low==s.zeros(2,1)
    assert s.expand((P*(low+z*h))[0]-z*(P*h)[0])==0


def direct():
    for u,w1,w2,z in product((F(-3,2),F(0),F(4,5)),repeat=4):
        h=(w1,w2)
        v=(u+z*w1,-u+z*w2)
        assert sum(v)==z*sum(h)
        assert not sum(v) or sum(h)
    for l0,l1 in product((F(-2,7),F(0),F(5,3)),repeat=2):
        forward_origin=l0
        reversed_origin=l0+l1
        assert (not forward_origin and not reversed_origin) == (not l0 and not l1)


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    (symbolic if mode=="standard" else direct)()
    print("true forward and reflected origins independently force both affine endpoint values to vanish")
