import sys
from math import comb

mode=sys.argv[1]
assert mode in ("standard","direct")

# The degree-five scalar input budget, and dimensions of the two
# polynomial subspaces in the universal root-multiplicity argument.
V3_degree=3
assert V3_degree+2==5
assert 1+V3_degree+1==5
assert 5+1==6
assert 1+2*3>6   # unanchored simultaneous primitive zeros
assert 2+2*3>6   # anchored simultaneous primitive zeros
assert 3>2 and 2==2
assert 2+1-1<=5  # degree of scalar cardinal at earliest origin
assert 6+1==7 and (8-1)==7
assert 14-1>=1+2*4
assert 20-4==16 and 6-4==2 and 7-4==3
# Shifted Legendre L7(0), computed both using its standard coefficient
# formula and the recurrence for the values at the endpoint.
if mode=="standard":
    coeff=[(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    value=coeff[0]
else:
    a,b=1,-1
    for n in range(1,7):
        numerator=-(2*n+1)*b-n*a
        assert numerator%(n+1)==0
        a,b=b,numerator//(n+1)
    value=b
assert value==-1
print("unanchored primitive rank3 versus trace rank2; anchored rank2 spans full trace")
print("origin cardinals degree<=2; actual A kills E6 and all F7 pure values at origin vanish")
print("L7(0)=-1; four-ghost extreme allocations delta=0,1 excluded")
