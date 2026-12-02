#!/usr/bin/env python3
"""Independent exact rational controls for the diagonal moment cancellations."""
from fractions import Fraction as F
from itertools import permutations, product
from sys import argv

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D=(1,-27,225,-825,1485,-1287,429)
def fwd_diag(t,k):
    return ((t/2)*t**k-t**(k+1)/F(k+1))/(t**3/6)
def p4(n,p):
    vals=[F(1)]
    for x in (F(0),*n):
        out=[F(0)]*(len(vals)+1)
        for i,v in enumerate(vals):
            out[i]-=v*x
            out[i+1]+=v
        vals=out
    return vals[p]
cnt=0
for t,d,delta in product(map(F,(1,2,7,-3)),map(F,(0,1,-2,4)),map(F,(0,1,3))):
    assert (fwd_diag(t,3),fwd_diag(t,4),fwd_diag(t,5))==(3*t/2,9*t*t/5,2*t**3)
    assert (fwd_diag(t,4)-t*fwd_diag(t,3))/6==t*t/20
    assert (fwd_diag(t,5)-t*fwd_diag(t,4))/6==t**3/30
    for k in (0,1,2):
        actual=(t**(4+k)/F(4+k)+d*fwd_diag(t,3+k))/6+delta*t**k*(d-t**3/6)-d*t**(k+1)/2
        assert actual==t**k*(d-t**3/6)*(delta-t/F(4+k))
    s=t**3/6
    assert (t*t/2,t**3/3+s,t**4/4+s*fwd_diag(t,3),t**5/5+s*fwd_diag(t,4),t**6/6+s*fwd_diag(t,5))==tuple(t**(i+1)/2 for i in (1,2,3,4,5))
    cnt+=1
for ns in permutations(map(F,(1,2,3,7,9)),4):
    s3=sum(a*b*c for a,b,c in __import__('itertools').combinations(ns,3))
    assert s3>0 and p4(ns,2)==-s3
    if direct:
        s=F(-5,13)
        # Direct substitution is independent of the cubic residual factorizations.
        assert s*__import__('math').prod(s-t for t in ns)==sum(p4(ns,i)*s**i for i in range(6))
print(cnt,"exact diagonal scalar and signed controls; 120 degree-five primitive signs")
