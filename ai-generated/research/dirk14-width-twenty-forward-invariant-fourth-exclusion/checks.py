from fractions import Fraction as F
import sys


def symbolic():
    import sympy as s
    t,x,y,u,v,a,b,c,d,e,f,o,q = s.symbols("t x y u v a b c d e f o q")
    C, X = s.diag(x,x,y), s.diag(x,y)
    A = s.Matrix([[a,0,0],[b,c,0],[d,e,f]])
    P, E = s.Matrix([[-t,1,0],[0,0,1]]), s.Matrix([[0,0],[1,0],[0,1]])
    Q = s.eye(3)-E*P
    actual = s.Matrix([[-t*u,u,v]])
    assert Q*C == C*Q and X*P == P*C
    assert actual*Q == s.zeros(1,3) and (P*A*E)[0,1] == 0
    assert s.expand((actual*E*P*s.Matrix([o,o,q]))[0]-(actual*s.Matrix([o,o,q]))[0]) == 0


def direct():
    for t in (F(-1),F(1),F(5,3),F(-4,9)):
        for x,y in ((0,2),(-3,0),(-1,7)):
            b = (-t*F(-7,4),F(-7,4),F(2,3))
            v0,v1 = 1-t,1
            for j in range(14):
                original = sum(bb*z**j for bb,z in zip(b,(x,x,y)))
                projected = b[1]*v0*x**j+b[2]*v1*y**j
                assert original == projected


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard", "direct")
    (symbolic if mode=="standard" else direct)()
    print("forward quotient retains original signed scalar moments under b^T E")
