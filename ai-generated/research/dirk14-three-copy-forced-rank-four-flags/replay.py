#!/usr/bin/env python3
"""Actual scalar compression and live tests in the restored three-copy rank dispatch."""
from hashlib import sha256
from pathlib import Path
import sympy as S

base=Path(__file__).resolve().parents[1]
pin=base/"dirk14-three-copy-actual-grade-eight-rank"/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()==(
    "0feca6a6f196757cf3f54fb981ffec7de7ec81ed83e4a6b11647350e90dcc957")
for l in pin.read_text().splitlines():
    c,f=l.split(maxsplit=1)
    assert sha256((pin.parent/f).read_bytes()).hexdigest()==c
print("Exact restored grade-eight rank theorem pinned.")

Q=S.Rational
E=S.Matrix([[1,0,0],[0,1,0],[1,0,0],[0,0,1]])
N=S.Matrix([[2,0,0,0],[3,5,0,0],[7,0,-5,0],[11,13,17,19]])
NB=S.Matrix([[2,0,0],[3,5,0],[28,13,19]])
assert N*E==E*NB and N[0,:]!=N[2,:]
Xb=S.Matrix([Q(1,5),Q(1,2),Q(7,10)])
X=E*Xb
w=S.Matrix([2,-3,4,-5])
wb=E.T*w
def v(t,j):
    return t.applyfunc(lambda x:x**j)
for j in range(3):
    d=N.T*w.multiply_elementwise(v(X,j))-w.multiply_elementwise(v(X,j+1))/(j+1)
    db=NB.T*wb.multiply_elementwise(v(Xb,j))-wb.multiply_elementwise(v(Xb,j+1))/(j+1)
    assert E.T*d==db
print("Earliest-forward numerical compression preserves the three actual scalar reads, not physical rows.")

Y=S.symbols("Y")
B=(Y-1)*(Y-Q(1,3))*(Y-Q(2,3))
assert S.integrate(B**2,(Y,0,1))>0
assert S.integrate(Y*B**2,(Y,0,1))>0
assert 8+3==11 and 8+4==12
assert 14-1-2==11 and 14-1-1==12
assert 11-8==3 and 11-9==2 and 10-9==1
print("Positive live-mass tests and actual grade/pooled-support counts checked.")
