"""Exact rank-two fifth-child defects on the saved physical width-11 inlet."""
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import cache
from math import prod
import importlib.util,sys
sys.dont_write_bytecode=True
research=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parents[1])))
src=research/'erk12-child4-raw-e-width9-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='1c1469f1aa4b41ba4e08ef32069a15d858e9ffdbeb60c64c2ff5b54c232b95f2'
sp=importlib.util.spec_from_file_location('saved_early_inlet',src)
W=importlib.util.module_from_spec(sp)
sp.loader.exec_module(W)
P,Q,QM,Algebra=W.P,W.Q,W.QM,W.Algebra
Z,O=W.Z,W.O
A11,q3,q4,qq5,I=W.A11,W.q3,W.q4,W.qq5,W.I
linsols,add,grow_layers=W.linsols,W.add,W.grow_layers

II=I+[8,9,10]
F,U=P.engine(A11)
C=P.clocks(A11)
D=[U(((),(),()))[i]-C[i]**4 for i in II]
CD=[C[i]*d for i,d in zip(II,D,strict=True)]
for t in P.layers[3]:
    assert [U(t)[i]-C[i]**4 for i in II]==D
H=lambda t:[U(t)[i]-C[i]**5 for i in II]
S=sorted(P.layers[4])
assert len(S)==9 and QM([D,CD]).rank()==2
V=QM([D,CD]).transpose()
mult=[]
for j,t in enumerate(S):
    k,K=linsols(V,H(t))
    assert k and not K
    assert all(x==k[0]*a+k[1]*b for x,a,b in zip(H(t),D,CD,strict=True))
    mult.append(k[0])
    print(j,t, 'D, CD coefficients',*[v.encl().str(10)for v in k])
assert QM([D,CD]+[H(t)for t in S]).rank()==2
print('all nine original size-five child defects lie in span(D,CD), exactly rank two')
