from fractions import Fraction as F
from itertools import product
import sys


def symbolic():
    import sympy as s
    u,v,t,r,q,l,m,n = s.symbols("u v t r q l m n")
    C = s.diag(0,0,0,1,1)
    I, Y = s.eye(5), s.eye(5)-C
    B = s.diag(r,r,r,q,q)
    low = s.Matrix([[u],[-u],[0],[v],[-v]])
    extra = s.Matrix([[0],[t],[-t],[0],[0]])
    P_f = s.Matrix([[1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,1]])
    P_r_unreversed = s.Matrix([[1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,1]])
    retained_C = s.diag(0,0,1)
    assert P_f*C == retained_C*P_f
    assert P_r_unreversed*Y == (s.eye(3)-retained_C)*P_r_unreversed
    assert P_f*low == s.zeros(3,1)
    assert P_r_unreversed*B*low == s.zeros(3,1)
    assert retained_C*P_f*extra == s.zeros(3,1)
    assert (P_r_unreversed*B*(low+extra))[2] == 0
    # Raw same-clock split identity after weighted multiplication, quotient,
    # and then retaining just the original c=1 fibre.
    head = s.Matrix([[0],[0],[0],[l],[m]])
    raw_b_at_one = s.Matrix([[0],[0],[0],[l*n],[m*n]])
    assert (P_r_unreversed*(raw_b_at_one-B*(low+extra)-n*head)).applyfunc(s.expand) == s.Matrix([[r*t],[-r*t],[0]])*(-1)


def direct():
    for a,b,c in product((F(-2,3),F(1,5),F(7,2)),repeat=3):
        f3 = (a,-a,0,b,-b)
        uf = (a,-a+c,-c,b,-b)
        weights = (F(-4),F(-4),F(-4),F(5),F(5))
        forward = lambda z: (z[0]+z[1],z[2],z[3]+z[4])
        reverse = lambda z: (z[4]+z[3],z[2],z[1]+z[0])
        weight = lambda z: tuple(w*q for w,q in zip(weights,z))
        assert forward(f3) == (0,0,0) and reverse(weight(f3)) == (0,0,0)
        assert forward(uf) == (c,-c,0)
        assert reverse(weight(uf))[0] == 0
        head, scale = (F(3),F(-1),F(4),b,c), a
        raw_b = tuple(x+scale*y for x,y in zip(weight(uf),head))
        assert reverse(raw_b)[0] == scale*reverse(head)[0]


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    (symbolic if mode=="standard" else direct)()
    print("forward extra invariant line transfers no ordinary covector to reflected origin")
