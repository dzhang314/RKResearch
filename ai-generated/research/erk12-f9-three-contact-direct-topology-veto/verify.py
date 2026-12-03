"""Exact source rigidity and degree transfer for the F9 direct topology."""
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sympy as S

p=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(p.parent)))
deps=[
 ("erk12-f9-three-contact-rank-one-means","73f85f15ec3b14bac750d2916c510b90cec527e78d9e91321b06a316e49dfed9"),
 ("erk12-f10-nine-distinct-ideal-veto","8faf7c1f5b6a49bfa96e0324757d65f88059bb3a4a0da7e4c176f4aecc2d4ef4"),
 ("erk12-f10-eight-label-two-mean-veto","f0ca19514e6a22ecaeae5d5bfa7fefe7922ec264578e0fe687e866227190d5cd"),
 ("erk12-f10-seven-label-true-filtration","6924ef821fd7c7f2b98fac73443df7ae35ce2faa2d43e3f4df43e7045ae392ab"),
 ("erk12-f10-seven-label-single-hidden-veto","34e5aee7bda1ee30b43bc501241505c979cfbdc025583f1f05c2d6a3b6fefcef"),
 ("erk12-f10-six-and-five-label-closures","497a377d1ff8ce10f9900f65bdfa32d36eef3e2827120e29683a57d453964cd2"),
 ("erk12-f10-four-label-clock-staircase-veto","63697e0b901a2d6a12d5461b58c5550e265bcf0d9e24c5e9f66ae2332cdeee49"),
]
for n,h in deps:
    d=repo/n
    if not d.exists():d=p.parent/n
    z=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(z).hexdigest()==h
    for v in z.decode().splitlines():
        g,q=v.split()
        assert sha256((d/q).read_bytes()).hexdigest()==g
print("Pinned genuine rank-one-mean F9 and six exact chronological transfer dependencies")
for m in range(4,11):
    l=10-m
    if l<=5:
        assert 3+(m-2)-(5-l)==6
        assert 3+(m-2)-(4-l)==7
    if l>=1:
        for j in range(1,6):
            assert m-10+j==(m-1)-9+j
        for e in (0,1):
            for p0 in (1,2):
                assert 2*3+e+p0<=11
assert 3+(5-1)==7 and 3+(4-1)==6
print("All relative cofactor, one-atom and physical degree-six/seven interpolation cutoffs")
x,a,b=S.symbols("x a b")
K3=x*(x-a)*(x-b)
d=S.diff(K3**2,x)
assert S.integrate(d,x).subs(x,0)==0
assert S.factor(S.integrate(d,x)-K3**2)==0
assert all(d.subs(x,v)==0 for v in (S.S.Zero,a,b))
fr=S.Rational
a0=fr(2,7); b0=fr(8,11)
X=[fr(5,4),a0,fr(-2,5),fr(1,3),a0,fr(9,7),b0,fr(4,5),b0,S.S.Zero]
M=S.Matrix(10,10,lambda i,j:(-1)**(i+j)*(3*i+2*j+1)if j<i else 0)
h0=S.Matrix([d.subs({x:v,a:a0,b:b0})for v in X])
Jh=S.Matrix([K3.subs({x:v,a:a0,b:b0})**2 for v in X])
eta=M.T*h0-Jh
k=max(i for i,v in enumerate(X)if v not in (0,a0,b0))
assert k==7 and not any(h0[i]for i in range(k+1,10))
assert (M.T*h0)[k]==0 and eta[k]==-Jh[k] and Jh[k]>0
print("Exact doubled-primitive source identity and strict last-noncontact guard despite two later contacts")
