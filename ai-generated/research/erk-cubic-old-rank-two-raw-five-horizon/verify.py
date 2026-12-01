"""Exact replay of the old prefix gates and of the general same-clock literalization."""
import runpy
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parents[1]
ap=ArgumentParser()
ap.add_argument("--repeat",type=Path,default=here/"erk-cubic-old-rank-two-necessary-repeat/verify.py")
ap.add_argument("--horizon",type=Path,default=here/"erk-cubic-old-rank-two-truthful-horizon/verify.py")
args=ap.parse_args()
assert sha256(args.repeat.read_bytes()).hexdigest()=="36315778b65cea6915662e8c49468a7170c49033ea11c5f11ebab54493fa502a"
assert sha256(args.horizon.read_bytes()).hexdigest()=="065ca7844ec1f55c349bcc14870b9013fc463b62a77195e3ff76e1e8454e1abb"
runpy.run_path(str(args.repeat));runpy.run_path(str(args.horizon))

# The permissible largest supported block is three rows at one clock.
# Coefficients may be zero or signed, but the last pivot is nonzero.
a,b,r,v,w=S.symbols("a b r v w")
z=1-a-b
C=S.diag(0,r,v,r,r,w)
one=S.ones(6,1)
clock=C*one
P=S.eye(6)
P[4,:]=S.Matrix([[0,a,0,b,z,0]])
assert P.det()==z and P*one==one and P*C==C*P
L=S.zeros(6)
for i in range(1,6):
    for j in range(1,i):L[i,j]=S.Symbol(f"L{i}_{j}")
    L[i,0]=clock[i]-sum(L[i,j]for j in range(1,i))
M=(P*L*P.inv()).applyfunc(S.cancel)
assert all(M[i,j]==0 for i in range(6)for j in range(i,6))
assert (M*one-clock).applyfunc(S.cancel)==S.zeros(6,1)
assert (P[4,:]*P.inv()).applyfunc(S.cancel)==S.eye(6)[4,:]
print("Actual last-supported row literalizes by a strictly causal same-clock change")

# Four-stage primitive moment identities, displayed independently
# from the original beta L versus beta(r-C) argument.
X,b0,b1=S.symbols("X b0 b1")
I=lambda p:S.integrate(p,(X,0,r))
assert all(S.cancel(I((r-X)*X**j)-I(X**(j+1))/(j+1))==0 for j in range(3))
Q=I(X*(b0+b1*X)**2)
M0=S.Matrix([[r*r/2,r**3/3],[r**3/3,r**4/4]])
assert S.cancel(Q-(S.Matrix([[b0,b1]])*M0*S.Matrix([b0,b1]))[0])==0
assert S.factor(M0.det())==r**6/72
print("Exact primitive moment identities and real nonzero quadratic-form determinant")
