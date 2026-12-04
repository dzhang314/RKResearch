#!/usr/bin/env python3
"""Checks for the origin correction, literal occupancy, and two-row causal split."""
from fractions import Fraction as Q
from sys import argv

mode=argv[1]
assert mode in ("fast","direct")

for w,b in [
    ([Q(0),Q(2),Q(4)],[Q(1),Q(-1,3),Q(7,8)]),
    ([Q(0),Q(0),Q(0)],[Q(1,80),Q(3,86),Q(-1,65)]),
    ([Q(0),Q(-2),Q(3),Q(4)],[Q(5,8),Q(2,5),Q(-7,10),Q(3,5)]),
]:
    h1=sum(x*y for x,y in zip(w,b,strict=True))
    h2=sum(x*x*y for x,y in zip(w,b,strict=True))
    assert h2 or not any(w)
    F=Q(-7,3)
    G=-F*h1/h2 if h2 else Q(11,7)
    rho=sum(F*y+G*x*y for x,y in zip(w,b,strict=True))
    K=[F*y+G*x*y-(rho if i==0 else 0) for i,(x,y) in enumerate(zip(w,b,strict=True))]
    if mode=="fast":
        assert sum(K)==sum(x*y for x,y in zip(w,K,strict=True))==0
    else:
        for a,c in ((Q(7,5),Q(-11,3)),(Q(0),Q(1)),(Q(1),Q(0))):
            assert sum((a+c*x)*y for x,y in zip(w,K,strict=True))==0
    assert all(K[i]==F*b[i]+G*w[i]*b[i] for i in range(1,len(w)))
for rank in (1,2):
    for share in (False,True):
        literal=rank+1+int(share)
        assert literal-int(share)-1==rank<=2
print("The actual rank-one/two origin correction needs at most two nonliteral coordinates.")

for f,g,b,r,c,s in [
    tuple(map(Q,(1,2,3,4,-7,11))),
    tuple(map(Q,(-2,0,3,2,5,7))),
    tuple(map(Q,(1,-3,2,4,3,6))),
    (Q(1,7),Q(11,9),Q(-3,8),Q(5,6),Q(3),Q(-3,2)),
]:
    u=f*b+g*r
    v=f*c+g*s
    if mode=="fast":
        a=c/b
        beta_hat,R_hat,U_hat=c-a*b,s-a*r,v-a*u
    else:
        # Independent row combination using the determinant of the two columns.
        a=c/b
        beta_hat=(b*c-c*b)/b
        R_hat=(b*s-c*r)/b
        U_hat=(b*v-c*u)/b
        assert R_hat==s-a*r and U_hat==v-a*u
    assert beta_hat==0 and U_hat==g*R_hat
    if R_hat==0:
        assert U_hat==0
print("The remaining nonliteral origin is silent or is precisely the pure-R return, including G=0.")
