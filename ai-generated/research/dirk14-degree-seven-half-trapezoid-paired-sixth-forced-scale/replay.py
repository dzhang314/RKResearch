#!/usr/bin/env python3
"""Exact old pad guards and Jacobi obstruction for the fixed-scale all-off fold."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from sympy import Matrix, Poly, QQ, Rational as Q, jacobi, symbols

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-paired-sixth-print-old"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "30f2a6bd64efdb975e282fd146bf1490cb7bc4b878516dc20fea622ce0419935"
)
spec=spec_from_file_location("paired_old",base/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)

printed=[]
for y in (Q(2,5),Q(6,7)):
    a=old.fixture(y)
    c,d,F,D,pure,rho=(a[k] for k in ("c","d","F","D","pure","rho"))
    pads=[Matrix([x**j*z for x,z in zip(c,d)]) for j in range(3)]
    b=Matrix.hstack(*(D*v for v in pads))
    assert b.rank()==3
    assert all(all(x==0 for x in Matrix([[c[i]**j for j in range(8)]])*b) for i in pure)
    assert c[0]==0 and c[7]==1 and rho[0]==rho[7]==0 and rho[9]
    printed.append((y,rho[9],c[10],rho[10]))
print("All three actual measured-zero decoder pads are independent; endpoint sixth prints zero, pure repeat sixth print live.")

X=symbols("X")
J=Poly(jacobi(6,1,1,2*X-1),X,domain=QQ)
S=J*Poly(X-1,X,domain=QQ)
m=lambda k:(S*Poly(X**k,X,domain=QQ)).integrate().eval(1)
assert [m(k) for k in range(7)]==[Q(-1,8)]+[0]*6
assert J.eval(Q(1,5))==-Q(917,15625)
roots=J.intervals(eps=Q(1,10**9))
assert len(roots)==6 and all(0<a<b<1 and n==1 for (a,b),n in roots)
print("Exact forced Jacobi moments and six simple scale choices; J6(1/5)=-917/15625 excludes scale 4/5.")
for y,R,t,T in printed:
    assert t==Q(1,3) and R and T
    norm=Poly(y*T*J.as_expr().subs(X,1-(1-X)*y)
              -t*R*J.as_expr().subs(X,1-(1-X)*t),X,domain=QQ)
    assert norm.degree()==6 and norm.gcd(J)==Poly(1,X,domain=QQ)
print("The actual fixed eleventh-print contacts for both embeddings are coprime to J6; no scale can pay them.")
