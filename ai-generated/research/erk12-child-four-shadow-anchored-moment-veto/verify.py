"""A low weighted-moment obstruction to the rank-deficient shadow continuation."""
from hashlib import sha256
from pathlib import Path
from os import environ
from flint import arb,arb_mat
import importlib.util,sys
sys.dont_write_bytecode=True
research=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parents[1])))
p=research/'erk12-child-four-unit-width17-beta2'/'verify.py'
assert sha256(p.read_bytes()).hexdigest()=='7be24c47a6997f8f1035021fcbe03cfbc11c2520f5fc47fde807ea95abedaa0a'
spec=importlib.util.spec_from_file_location('fixed_inlet',p)
W=importlib.util.module_from_spec(spec)
spec.loader.exec_module(W)

P=W.P;Q=W.Q;Z=Q(0);O=Q(1)
from flint import fmpq_mat
P.A=Q
C=P.clocks(W.A12); I=W.II
D,H,_=W.V0
a,b=Q(65262059882,4227330687),-Q(17725922496,1409110229)
f=[O+a*d+b*h for d,h in zip(D,H,strict=True)]
unit=I.index(11)
assert C[11]==1 and f[unit]==0 and f[0]==1
g=[q/(1-C[i]) if i!=11 else Z for i,q in zip(I,f,strict=True)]
M=fmpq_mat([[C[i]**j for j in range(5)]+[d]for i,d in zip(I,D,strict=True)])
sol,ker=W.linsols(M,g); assert sol is not None and not ker
p=sol[:-1];rho=sol[-1]
assert p[0]==1
assert all(P.val(p,C[i])+rho*d==q for i,d,q in zip(I,D,g,strict=True))
assert [P.fun(p,j)for j in (4,5,6)]==[Q(1,96),Q(1,600),Q(1,4320)]
for k in range(5):
    assert P.beta(k,3)+11880*P.beta(k,7)==Q(k==0,1680)+36*P.beta(k,4)-540*P.beta(k,5)+3960*P.beta(k,6)
g3=P.fun(p,3)+11880*P.fun(p,7)-Q(120)*P.beta(0,6)/Q(7,99)
miss=P.beta(0,2)-3*g3
assert miss==Q(1,11760)
# The exact arrays satisfy the unit-mass premises of the transfer argument.
assert W.q4[11:]==[] and W.p6[-1]==0 and W.p7[-1]*11880+W.q3[-1]==0
assert W.q3[-1]!=0
assert all(v[-1]==0 for v in W.k6+W.k7)
# Verify the independent comparison against the actual real unit-cleared
# inlet. This is secondary to the exact recurrence proof.
P.A=arb
U=W.C; J=I+list(range(12,16))
phi=[1+a*d.a+b*h.a for d,h in zip(W.V[0],W.V[1],strict=True)]
qq=W.weights[-1]
value=sum((3*qq[i].a*y/(1-U[i].a)for i,y in zip(J,phi,strict=True)if i!=11),arb(0))
assert (arb(P.beta(0,2))-value-arb(miss)).contains(0)
assert not (arb(P.beta(0,2))-value).contains(0)
print('late-family fixed low-vector discrepancy',miss)
print('a shadow that deletes both unit masses cannot satisfy the required lower weighted identities')
