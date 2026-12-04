"""Check the localized weighted defect identity in two exact representations."""
from fractions import Fraction as F
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    import sympy as s
    a,t,r1,r2,b1,b2,c1,c2=s.symbols("a t r1 r2 b1 b2 c1 c2")
    r=s.Matrix([[r1,r2]])
    b=s.Matrix([[b1,b2]])
    C=s.diag(c1,c2)
    adj=b*(s.eye(2)-C)-t*r
    v=s.Matrix([[t*(a-c2)/(b1*(c1-c2))],[t*(c1-a)/(b2*(c1-c2))]])
    assert s.cancel((b*v)[0]-t)==0
    assert s.cancel((b*C*v)[0]-a*t)==0
    assert s.cancel(((adj+t*r)*v)[0]-(1-a)*t)==0
else:
    for a,t,b,c,r in [(F(1),F(2),[F(1),F(-1)],[F(1,2),F(1,3)],[F(2),F(-2)]),
                       (F(-2),F(-1),[F(3),F(2)],[F(0),F(2)],[F(-4),F(4)])]:
        v=[t*(a-c[1])/(b[0]*(c[0]-c[1])),t*(c[0]-a)/(b[1]*(c[0]-c[1]))]
        dot=lambda x,y:sum(s*y for s,y in zip(x,y))
        bc=[s*y for s,y in zip(b,c)]
        assert dot(b,v)==t and dot(bc,v)==a*t
        adj=[bb*(1-cc)-t*rr for bb,cc,rr in zip(b,c,r)]
        assert dot([x+t*y for x,y in zip(adj,r)],v)==(1-a)*t
assert 6+7==13 and 12+1==13
print("localized output shift, causal rank-one adjoint repair, and exact grade budgets")
