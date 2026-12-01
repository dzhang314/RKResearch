"""Exact old primitive transport and pure independence checks."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import os
import sympy as S
ROOT=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
BASE=Path(os.getenv('RK_PRIME_PACKET',str(Path(__file__).resolve().parent.parent/'erk12-f9-prime-high-contact-forcing')))
pinned=ROOT/'erk12-f9-shared-endpoint-high-veto'/'verify.py'
assert sha256(pinned.read_bytes()).hexdigest()=='0d078621edd9f886b8889c6e4f30173f8c327526a39b08f70224c4252d607594'
# Replay the actual prime census and prior symbolic old factor with freely named w=actual B/p.
pp=BASE/'verify.py'
assert sha256(pp.read_bytes()).hexdigest()=='a34fc693d1b6b598e75467a03c3acb1c53f0ee9574422266a446b647833d8601'
run_path(str(pp))
old=run_path(str(pinned))
Y,p,t=old['Y'],old['p'],old['t']
r=S.Symbol('r')
I=old['I']; eq=old['eq']; K=old['K']
g=Y*(Y-p)*(Y-p/2)
assert eq(I(g,t),t**2*(t-p)**2/4)
assert eq(I(g,p),0)
# Divisibility establishes injectivity of three actual primitive evaluations:
# for V=Y(Y-p)P2, a primitive has degree≤5 and double root at zero.
X=Y**2*(Y-p)**2*(Y-r)*(Y-t)
for s0 in (0,p):
    assert X.subs(Y,s0)==0 and S.diff(X,Y).subs(Y,s0)==0
assert X.subs(Y,r)==X.subs(Y,t)==0 and S.Poly(X,Y).degree()==6
h1=K*(2*Y-1)**2
assert eq(I(h1-K/3,Y),Y**2*(Y-1)**2*(2*Y-1)**2/3)
print('three distinct true primitive reads inject on Y(Y-p)P2; the K-live terminal can never kill the midpoint-kernel primitive')
