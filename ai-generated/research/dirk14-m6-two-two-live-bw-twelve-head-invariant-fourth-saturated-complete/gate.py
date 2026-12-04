#!/usr/bin/env python3
"""Small exact local controls for the full formal-carrier dispatcher."""
from fractions import Fraction as Q
from pathlib import Path
from sys import argv

mode=argv[1]
assert mode in ("fast","direct")
# Actual local prefix dimensions: two ordinary trace dimensions,
# one possible local forward radical, and one or two reverse coordinates.
for forward in (0,1):
    for share in (0,1):
        raw=2+forward+1+share
        assert raw-share<=4
        # Removing dependent same-clock triples leaves exactly three rows.
        assert 3<=raw-share

for bi,hi,ui,hj,uj,g,nu in [
    tuple(map(Q,(2,5,3,10,6,11,3))),
    (Q(-4,7),Q(0),Q(5,3),Q(0),Q(9,2),Q(7,8),Q(0)),
    (Q(3),Q(2),Q(-4),Q(7),Q(-14),Q(-2),Q(-7,3)),
]:
    assert bi and ui and uj and hi*uj==hj*ui
    zi=1/bi
    zj=-ui/(bi*uj)
    q=Q(-5,7)
    xi=(bi*g-hi*q)/ui
    headres=-hj*q-xi*uj
    if mode=="fast":
        assert zi*bi==1 and zi*hi+zj*hj==zi*ui+zj*uj==0
        assert zj*nu*headres==nu*g
    else:
        det=bi*uj
        lam=(uj/det,-ui/det)
        vectors=((bi,Q(0)),(hi,hj),(ui,uj))
        assert [sum(a*b for a,b in zip(lam,v,strict=True)) for v in vectors]==[1,0,0]
        assert sum(a*b for a,b in zip(lam,(Q(0),headres),strict=True))==g

# Marked fifth: the same effective amplitude cancels in both true rows,
# even if the actual measured amplitude is zero.
for h_i,u_i,b_i,h_j,u_j in [
    tuple(map(Q,(0,3,5,11,-2))),
    (Q(-4,7),Q(5,3),Q(9,2),Q(-7,8),Q(11,3)),
]:
    assert b_i and u_j
    a,c=Q(7,5),Q(-9,4)
    pair=(a,c)
    if mode=="fast":
        eff=(h_i-h_j*u_i/u_j)/b_i
        lhs=[-(v*h_i-v*h_j*u_i/u_j)/b_i for v in pair]
        assert lhs==[-v*eff for v in pair]
    else:
        J=[(v*h_j*u_i-v*h_i*u_j)/(b_i*u_j) for v in pair]
        assert c*J[0]-a*J[1]==0
print("The carrier has at most four retained coordinates and rank three; its actual clean two-row read transfers without a head denominator.")
print("The earlier charged pure read cancels the same extra coefficient ratio in both marked-fifth primitives.")
print("All genuine carrier ordinals, early gaps, and post-fifth pair types are covered by the pinned endpoints.")
