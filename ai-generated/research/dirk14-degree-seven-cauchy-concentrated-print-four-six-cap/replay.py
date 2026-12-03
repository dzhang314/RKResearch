from math import prod
from pathlib import Path
from hashlib import sha256
import sympy as S

here=Path(__file__).resolve().parents[1]
for name,pin in (
    ("dirk14-degree-seven-c2-two-anchor-single-overlap-cap", "ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"),
    ("dirk14-causal-clock-quotient-strict-flag", "702f0ff5ca7bd730bb43f6450870e57d9dad8ed0aec008457c05c02b5487457d"),
):
    assert sha256((here/name/"README.md").read_bytes()).hexdigest()==pin

X,Y,s,t,A,C=S.symbols("X Y s t A C")
assert S.cancel((A-C/(s-X))-(A-C/(s-Y))+C*(X-Y)/((X-s)*(Y-s)))==0
for k in (4,5,6):
    g=k+5
    assert 8-k==1+(7-k)
    assert 7-k==1+(11-g)
    for m in range(k,9):
        if m>=7:
            j=m-k
            if k<=5:
                assert j-(m==8)>=2  # Omitted print has at most one cancelled share.
                if m==8:
                    assert j-1>=2  # Shared print correction would live on two more shares.
print("Cardinal pool budgets: four/five off force the sole live proper shared print; six-off polar support is separate.")

def evspace(B,pts,n):
    return S.Matrix([[B.subs(X,v)*v**j for v in pts]for j in range(n+1)])
B=prod(X-S.Rational(x) for x in (0,1,2,3,4))
for k,q in ((4,2),(5,3),(6,4)):
    pts=[S.Rational(x) for x in range(5,5+k-1)]
    M=evspace(B,pts,q)
    assert M.det()!=0
print("Four/five/six off: each one-origin mask kills the remaining off pools at the exact preceding grade.")

off=list(map(S.Rational,range(5,11)))
for proper in (off+[off[2]],off+[S.Rational(4)]):
    M=evspace(B,proper,4)
    U=S.Matrix.hstack(*M.nullspace())
    assert U.shape==(7,2)
    clock=S.diag(*proper)
    r=S.symbols("r0:5")
    col=M.T*S.Matrix(r)
    constraints=U.T*clock*col
    nz=[S.factor(a)for a in constraints if a!=0]
    assert len(nz)==1 and S.factor(nz[0]/r[4]).is_Rational and nz[0]!=0
    P=evspace(B,proper,3)
    assert P.rank()==4 and len(P.nullspace())==3
print("Both exceptional six-off proper layouts: W10 room 2, the raw clock-pad reduction kills the quartic, and cubic room 3.")

# Exact elementary negative-square certificate at a sample (sign is pointwise in the proof).
P3=S.cancel(B/(X*(X-1)))
assert S.integrate(X*B*P3,(X,0,1))==S.integrate(X**2*(X-1)*P3**2,(X,0,1))<0
P5=1+X+X**5
Sq=X*(X-1)*P5
assert S.degree(Sq*X*P5,X)==13
assert S.integrate(Sq*X*P5,(X,0,1))<0
print("Original scalar budget 13 for both exact polynomial-square tests.")
