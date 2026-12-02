"""Exact local coefficient controls; the causal argument is in README.md."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
n=0
for v in (1,2,3):
    x=Q(-7,9);d=Q(11,17);b=Q(-3,8);g=Q(2,19)
    roots=(Q(1,7),Q(3,8),Q(2,3),Q(7,8))
    for seen in roots+(Q(0),x):
      for k in (0,1,2):
        R=Q((v+4)*(k-2),13)
        if v+k==1:R=Q(0)
        if v+k==2:R=Q(1)
        target=seen**(k+1)/(v+k+1)+g*R
        # Reconstruct the coefficients of d and b by a literal difference.
        h0=d*target-g*(b*seen**(v+k+1)/(v+k+1)+d*R)
        delta=(d-g*b*seen**v)
        if direct:
            a=target-g*R
            w=-g*seen**(v+k+1)/(v+k+1)
            assert h0==a*d+w*b and a==seen**(k+1)/(v+k+1)
            assert w==-g*seen**v*a
        else:assert h0==delta*seen**(k+1)/(v+k+1)
        if seen:
            u=seen/(v+k+1)
            u1=seen/(v+k+2)
            assert u!=u1
        n+=1
    # Independently check the moment budget and the nonzero remaining read.
    assert v+1<=4 and g*Q(1,v+2)!=0
print(n,"exact pure-defect coefficient and nonzero-clock diagonal controls")
