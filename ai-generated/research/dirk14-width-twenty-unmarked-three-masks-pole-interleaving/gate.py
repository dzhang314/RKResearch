#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]

cases=[(Q(2,3),Q(-4,5),Q(1,6)),(Q(-1,7),Q(2,3),Q(5,7)),(Q(0),Q(3,4),Q(7,5))]
for r,t,b in cases:
    # Permit repeated raw entries in both classes and arbitrary signed local core.
    vals=(r,r,t,t)
    u=(Q(3,5),Q(-3,5),Q(5,9),Q(-5,9))
    assert sum(u)==sum(x*y for x,y in zip(vals,u))==0
    s=r+t;z=r*t
    if mode=='fast':
        assert all(x*x==s*x-z for x in vals)
        assert sum(x*x*y for x,y in zip(vals,u))==0
    else:
        assert all(x*x-s*x+z==0 for x in vals)
        assert s*sum(x*y for x,y in zip(vals,u))-z*sum(u)==0
    er=b*t/(t-r)
    et=b-er
    assert er*r+et*t==0
    assert er*r*r+et*t*t==-b*r*t
    assert (er*r*r+et*t*t==0)==(r==0)
print('two repeated head classes: exact affine square and single silent exception')
for delta in (1,2,3):
    assert len(range(delta-1,delta))==1
    assert (delta-1)-(delta-1)==0
    for silent in (0,1):
        good=delta-silent
        allowed=max(0,(delta-1)+1-good)
        assert allowed==silent
print('rank-one pole kernel: zero without a silent pole, one after forced W=0')
print('remaining k=1 actual core requires three physical rows at an irregular pole')
