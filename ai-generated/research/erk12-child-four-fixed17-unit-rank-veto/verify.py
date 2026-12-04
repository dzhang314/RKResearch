"""Exclude every final two-row extension of the certified width-17 inlet."""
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
P=W.P
F,_=P.engine(W.A17)
T=[t for S in P.layers[:9]for t in sorted(S)]
assert len(T)==486
M=[F(t)[:]for t in T]
ids=list(range(len(M)))
piv=[]
for i in range(17):
    j=max(range(i,len(M)),key=lambda k:float(M[k][i].abs_lower()))
    M[j],M[i]=M[i],M[j];ids[j],ids[i]=ids[i],ids[j]
    a=M[i][i]
    assert not a.contains(0)
    piv.append(a)
    for r in range(i+1,len(M)):
        a=M[r][i]/M[i][i]
        for c in range(i+1,17):M[r][c]-=a*M[i][c]
assert all(abs(a)>arb('9.37e-5')for a in piv)
J=ids[:17]
det=arb_mat([F(T[i])for i in J]).det()
assert not det.contains(0)
assert W.C0[11]==1 and (sum(W.A17[-1],arb(0))-1).contains(0) # exact endpoint via the row solve
assert W.B2[11]>arb('6e-5') and W.B2[16]>arb('9e-5')
print('original grade-nine profile rank 17, minor zero-based tree indices:',J)
print('determinant enclosure',det.str(12))
print('two nonzero unit-clock masses',W.B2[11].str(10),W.B2[16].str(10))
print('arbitrary final two strict rows cannot give order twelve on this fixed prefix')
