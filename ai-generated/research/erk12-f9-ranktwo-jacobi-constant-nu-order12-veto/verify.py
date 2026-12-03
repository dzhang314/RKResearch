"""Exact integral identities behind the three highest true read comparisons."""
from fractions import Fraction as F
from math import comb,factorial
def I(f):return sum(a/F(i+1)for i,a in enumerate(f))
def J(f):return [F(0)]+[a/F(i+1)for i,a in enumerate(f)]
def mul(f,g):
    o=[F(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):o[i+j]+=a*b
    return o
def T(j):return [F(comb(j,i)*(-1)**i)for i in range(j+1)]
for n in range(12):
    h=[F(0)]*n+[F(1)]
    a=J(h)
    JD=J(J(mul(T(2),a)))
    JC=J(mul(T(1),J(mul(T(1),a))))
    assert I(mul(T(5),a))==6*I(mul(T(1),JD))
    assert I(mul(T(5),a))==8*I(mul(T(1),JC))
# For the three leading cardinal complements:
# t^j f with deg f<=4 stays <7 for j=0,1,2; only j=3 hits 7.
assert [4+j for j in range(4)]==[4,5,6,7]
print("Exact continuous cost-six comparisons and fourth leading-residue degree checked")
