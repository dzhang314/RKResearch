"""Exact orthogonality and outward ratio separation for all four F11 heads."""
from hashlib import sha256
from itertools import permutations
from os import environ
from pathlib import Path
import sys
import sympy as S
from flint import fmpq

D=Path(__file__).resolve().parent
P=Path(environ.get("F11_FORWARD_DIR",
          D.parent/"erk12-f11-real-dense-six-three-contacts"))
assert sha256((P/"model.py").read_bytes()).hexdigest()==\
    "deaaa444a303d313f5f0e9a6c0a309e04cedf116f11ca0b89312dd6e38a12e16"
sys.path.insert(0,str(P))
from model import birth,interval,div

X=S.Symbol("X")
G=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
for k in range(5):
    assert S.integrate(G*X**(k+1)*(1-X),(X,0,1))==0
R=S.Poly(G,X).intervals(eps=S.Rational(1,10**90))
assert len(R)==5 and all(0<lo<=hi<1 and m==1 for (lo,hi),m in R)
roots=[interval(iv) for iv,m in R]
ratios=[div(a,b) for a,b in permutations(roots,2)]
assert len(ratios)==20
print("Lobatto7: exact orthogonality through degree four and five disjoint simple interior roots")
for i in range(2):
    for sign in (-1,1):
        _,_,x,y,_,_,_=birth(i,sign)
        assert x>0
        if sign==1:
            assert y<0
            print("F11 fibre",i,sign,": opposite-sign nonzero contacts; no real rescaling puts both in (0,1)")
        else:
            assert y>0
            r=div(x,y)
            assert all(abs(r-z)>fmpq(1,100) for z in ratios)
            print("F11 fibre",i,sign,": all 20 ordered interior-node ratios separated by > 1/100")
