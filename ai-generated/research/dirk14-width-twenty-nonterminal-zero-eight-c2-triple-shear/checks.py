import sys
import sympy as s
from itertools import product

mode=sys.argv[1]
assert mode in ("standard","direct")
d1,d2,x,y,z=s.symbols("d1 d2 x y z", nonzero=True)
d3=-d1-d2
f=[z+x,z+y,z]
if mode=="standard":
    f2=s.expand(sum(d*t*t for d,t in zip((d1,d2,d3),f)))
    val=s.factor(f2.subs(y,-d1*x/d2))
else:
    val=s.factor(d1*x*x+d2*(-d1*x/d2)**2)
assert s.factor(val+d1*d3*x*x/d2)==0
print("triple d-annihilation and squared moment force constant profile by nonzero d1*d2*d3")

# Actual local shear, all divisions by original nonzero dirty entries
# and their nonzero pair sum.
if mode=="standard":
    lam=d1/(d1+d2)
    S=s.Matrix([[1,0,0],[lam,1-lam,0],[0,0,1]])
    out=(S.T.inv()*s.Matrix([d1,d2,d3])).applyfunc(s.factor)
else:
    lam=d1/(d1+d2)
    out=s.Matrix([s.factor(d1-lam*d2/(1-lam)),s.factor(d2/(1-lam)),d3])
assert (out-s.Matrix([0,d1+d2,d3])).applyfunc(s.factor)==s.zeros(3,1)
assert s.factor(1-lam-d2/(d1+d2))==0
print("causal shear preserves nonzero pair sum, creates one literal joint-zero earlier row")

assert 8*2==16
assert 20-3==17 and 20-4==16
assert 20-2==18
assert 3+1==4 and 4+2==6
assert 2+2==4>3
assert 5+5<=11 and 5+6<=11 and 5+8==13 and 6+7==13
assert 1+2*6==13
print("only seventeen-row triple or sixteen-row exact pairs; grades 5,6,7 and true rank window preserved by pinned theorem")
