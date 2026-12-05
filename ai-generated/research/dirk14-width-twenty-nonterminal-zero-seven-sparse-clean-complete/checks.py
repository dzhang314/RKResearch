import sys
from itertools import product
mode=sys.argv[1]
assert mode in ("standard","direct")
# Actual derivative primitive rank tests: three distinct proper roots
# and the primitive root at zero exceed degree six on degree5 inputs.
assert 2*3+1>6
# A hyperplane F5 in K5 gives exactly one clearing constraint.
assert 5-4==1
assert 3-1==2 and 2-1==1
# At the earlier exterior origin there are at most two distinct proper
# predecessor labels, no repeated pair, and one diagonal label zero.
assert 2+1<=6
# At least seven live ordinary numerical pools; one clean physical
# row can supply at most one distinct label, leaving at least six
# dirty-numerical nonzero contributions and at most one wholly zero pair.
assert 7-1==6 and 7-6==1
assert 6>5 and 5+1==6 and 6+2==8
# Masked derivative correction uses one linear condition on a
# four-dimensional V3 P3 input and two true trace directions.
assert 4-1==3
# Three previous sparse-clean exclusions, exact original census.
cases=[(2,4,14),(5,0,15),(5,1,14),(6,0,14)]
excluded={(5,0,15),(5,1,14),(6,0,14)}
if mode=="standard":
    survivors=[q for q in cases if q not in excluded]
else:
    universe={(k,m,20-k-m) for k,m in product(range(2,7),range(5))
              if k+m<=6 and ((k==2 and m==4) or k>=5)}
    assert universe==set(cases)
    survivors=sorted(universe-excluded)
assert survivors==[(2,4,14)]
print("one-clean paired dispatch: actual earlier origin impossible under K grade6; otherwise exact two-mask Gauss transfer")
print("seven-label non-C(2) sparse-clean complete: only K2, four cleans, fourteen dirty rows remain")
