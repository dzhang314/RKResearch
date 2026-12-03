"""Check the gate Jacobian and Hensel data over the prime field."""
import itertools
import json
import math
import sys

data = json.load(sys.stdin)
matrix = data["M"]
det = 0
for perm in itertools.permutations(range(6)):
    inversions = sum(perm[i] > perm[j] for i in range(6) for j in range(i+1,6))
    det += (-1)**inversions * math.prod(matrix[i][perm[i]] for i in range(6))
assert det % 29 == 21
assert data["lift"] == [670, 340, 130, 405, 510, 737]
assert all(f % 29 == 0 and (f//29 + sum(x*y for x,y in zip(row,data["correction"]))) % 29 == 0
           for f,row in zip(data["f"],matrix))
print("Jacobian determinant mod 29: 21; first Hensel correction verified.")
