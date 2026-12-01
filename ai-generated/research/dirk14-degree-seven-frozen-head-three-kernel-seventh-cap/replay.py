"""Outward exact gcd exclusion for the three correctly matched old relations."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    old=run_path(str(root/"dirk14-degree-seven-origin-paid-old-bank/replay.py"))
    lit=run_path(str(root/"dirk14-degree-six-grade-eight-seventh-old-kernel/replay.py"))
p,q,r=old["basis"]
Q,O,add,mul,scale,rem=(lit[k] for k in ("Q","O","add","mul","scale","rem"))
R=lit["reds"]
assert all(0 not in a[1] for a in (p,q,r))
assert p[5]==p[6]==q[6]==O
A,B=[[p[k]*R[k-1][i] for k in range(1,5)] for i in (2,1)]
C=p[1]*R[0][0]
E,F=[[((q[1]*p[k]-p[1]*q[k])*R[k-1][i]) for k in range(2,6)] for i in (2,1)]
G,H=[[((r[1]*p[k]-p[1]*r[k])*R[k-1][i]) for k in range(2,7)] for i in (2,1)]

def certificate(a,b):
    hist=[]
    while b:
        assert len(b)<len(a) or not hist
        assert 0 not in b[-1] and b[-1].is_finite()
        hist.append(len(b)-1)
        a,b=b,rem(a,b)
    assert len(a)==1
    return hist,a[0]
hist,v=certificate(E,F)
assert hist==[3,2,1,0] and Q("-1.70e-4")<v<Q("-1.69e-4")
S=add(mul(E,H),scale(mul(F,G),-1))
P=add(mul(A,mul(F,F)),scale(mul(B,mul(F,E)),-1),scale(mul(E,E),C))
# S(0)=P(0)=0 exactly by the degree-two monomial R2 ratio and the
# first two Rk both vanishing at the inherited clock 3/2.
assert 0 in P[0] and 0 in S[0]
assert 0 not in E[0]
assert len(S)==8 and 0 not in S[-1] and len(P)==10 and 0 not in P[-1]
assert 0 not in S[1] and 0 not in P[1]
hist,v=certificate(P[1:],S[1:])
assert hist==[6,5,4,3,2,1,0] and Q("-6.40e-5")<v<Q("-6.39e-5")
print("Exact separated degree-seven-fold seventh test: affine slope and constant have no common zero (all four pivots live).")
print("After removing the exact zero dilation, degree-eight and degree-six eliminants are coprime with seven live quotient pivots.")
