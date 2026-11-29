#!/usr/bin/env python3
"""Exact integer coefficients for the differential and scaled commutator gates."""
D = [-1, 20, -120, 300, -330, 132]
L = D[5]
get = lambda v, i: v[i] if 0 <= i < len(v) else 0
diff = lambda v: [i * v[i] for i in range(1, len(v))]
dp, dpp = diff(D), diff(diff(D))
jac = [
    get(dpp, j-1) - get(dpp, j-2) + 2*get(dp, j) - 4*get(dp, j-1) + 40*D[j]
    for j in range(6)
]
assert jac == [0] * 6
assert D[0] == -1 and sum(D) == 1

# Column j of C is 132 X^(j+1) reduced by D; derivation uses P4 representatives.
C = [[(L * (i == j+1) if j < 4 else -D[i]) for j in range(5)] for i in range(5)]
M = [[(j if i == j-1 else 0) for j in range(5)] for i in range(5)]
comm = [[sum(M[i][r]*C[r][j] - C[i][r]*M[r][j] for r in range(5))
         for j in range(5)] for i in range(5)]
assert comm == [[L * (i == j) - dp[i] * (j == 4) for j in range(5)] for i in range(5)]
Dprime = dp
assert Dprime[0] == sum(Dprime) == 20

from fractions import Fraction

def residue_times_x(v):
    a = Fraction(v[-1], L)
    return [Fraction(get(v, j-1)) - a*D[j] for j in range(5)]

x_dp = residue_times_x(Dprime)
xm_dp = [a-b for a,b in zip(x_dp,Dprime)]
xxm_dp = residue_times_x(xm_dp)
assert [v[4] for v in [x_dp,xm_dp,xxm_dp]] == [330,-330,-105]
print("PASS: fixed Jacobi/commutator identities and characteristic-zero endpoint residues")
