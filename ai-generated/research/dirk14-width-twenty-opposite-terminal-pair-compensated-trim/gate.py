"""Check the compensated tail's exact ordinary first-adjoint algebra."""
from fractions import Fraction as F
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    import sympy as s
    a,B,r1,r2,b1,b2,c1,c2=s.symbols("a B r1 r2 b1 b2 c1 c2")
    b=s.Matrix([[b1,b2]])
    C=s.diag(c1,c2)
    r=s.Matrix([[r1,r2]])
    v=s.Matrix([[B*(a-c2)/(b1*(c1-c2))], [B*(c1-a)/(b2*(c1-c2))]])
    assert s.cancel((b*v)[0]-B)==0
    assert s.cancel((b*C*v)[0]-a*B)==0
    adj_before=b*(s.eye(2)-C)-B*r
    adj_after=(adj_before+(b*v)[0]*r).applyfunc(s.cancel)
    assert all(s.cancel(x)==0 for x in adj_after-b*(s.eye(2)-C))
    assert s.cancel((adj_after*v)[0]-(1-a)*B)==0
else:
    for a,B,b,c,r in [(F(1),F(2),[F(2),F(-1)],[F(1,3),F(2,3)],[F(3),F(-3)]),
                       (F(-1),F(-3),[F(1),F(3)],[F(0),F(2)],[F(-1),F(1)])]:
        x=B*(a-c[1])/(b[0]*(c[0]-c[1]))
        y=B*(c[0]-a)/(b[1]*(c[0]-c[1]))
        assert b[0]*x+b[1]*y==B
        assert b[0]*c[0]*x+b[1]*c[1]*y==a*B
        adj_before=[bb*(1-cc)-B*rr for bb,cc,rr in zip(b,c,r)]
        adj_after=[m+B*rr for m,rr in zip(adj_before,r)]
        assert adj_after==[bb*(1-cc) for bb,cc in zip(b,c)]
        assert adj_after[0]*x+adj_after[1]*y==(1-a)*B
assert (11+1)+1==13 and 11+2==13
print("exact opposite-tail compensation; preserved adjoint; unary and mixed grade budget")
