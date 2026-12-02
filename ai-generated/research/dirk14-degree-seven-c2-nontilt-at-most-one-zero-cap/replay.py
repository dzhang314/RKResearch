"""Exact eight-off cofactor audit and fixed-bank case-packet inventory."""
from hashlib import sha256
from math import prod
from pathlib import Path
from sympy import Matrix, Rational as Q, expand, symbols

root=Path(__file__).resolve().parents[1]
hashes={
    "dirk14-degree-seven-c2-all-live-shared-label-cap":
        "0bd619318c3352686d862e7ddca8ee402e79f10dd05bdd628560b0cd88b6c7ad",
    "dirk14-degree-seven-c2-one-zero-at-shared-cap":
        "7bdad6381ce76f9839552957472157967823fca4724a3315a7ef5ddd12cb72e8",
    "dirk14-degree-seven-c2-seven-off-naked-zero-cap":
        "16534fda17b25f23f8edc4b900d26580bc47eb4763e669060da2e7b4aadcca74",
    "dirk14-degree-seven-c2-seven-off-dead-pair-cap":
        "30eaea629db417d7544f31bb0a720bdfd8303c7e6d409ec4a5ebf61aa85001f5",
    "dirk14-degree-seven-c2-one-off-zero-four-six-cap":
        "8240805f85ecbd8a851d0169dc9ed51f65d35e7afb74ee2c8de98f4812de3e6f",
    "dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture":
        "8c5273bc9b73c8fd2e749c8c57a9c3dda29b8bf026bfeabf1d413edfa7ca4cb9",
}
for n,want in hashes.items():
    assert sha256((root/n/"SHA256SUMS").read_bytes()).hexdigest()==want
print("All six immutable fixed-bank and exactly-one-zero source manifests matched.")

d,x,w=symbols("d x w")
assert expand(w*(d*x-x*x/2).subs(d,x)-w*x*x/2)==0
ys=list(map(Q,(2,3,4,5,6,7,8,9)))
old=list(map(Q,(0,1,-1,-2,-3)))
B=[prod(y-z for z in old) for y in ys]
G=[1/(B[i]*prod(y-z for z in ys if z!=y)) for i,y in enumerate(ys)]
assert all(sum(a*b*y**k for a,b,y in zip(G,B,ys))==0 for k in range(7))
P=Matrix([[a*y**k for a,y in zip(G,ys)] for k in range(5)])
A=Matrix([[b*y**k for k in range(3)] for b,y in zip(B,ys)])
assert P.rank()==5 and A.rank()==3 and P*A==Matrix.zeros(5,3)
assert (2+2*(5+2-2))<=13 and 2+6+5==13 and 7+5<=13
print("Exact raw first-live residual, five independent cofactor pads, and all sparse/endpoint degree budgets.")
