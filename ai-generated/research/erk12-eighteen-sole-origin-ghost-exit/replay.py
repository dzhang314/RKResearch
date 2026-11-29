"""Exact origin model and degree-six Jacobi pencil ledger."""
from fractions import Fraction as Q

L = [1, -42, 420, -1680, 3150, -2772, 924]
J5_raw = [-6, 105, -560, 1260, -1260, 462, 0]
J6_raw = [7, -168, 1260, -4200, 6930, -5544, 1716]


def moment(f, shift):
    return sum(Q(a, i + shift + 1) for i, a in enumerate(f))


assert L[0] == sum(L) == 1
assert all(moment(L, k) == 0 for k in range(6))
assert all(moment(J5_raw, k + 1) == 0 for k in range(5))
assert all(moment(J6_raw, k + 1) == 0 for k in range(6))
assert [13 * t for t in L] == [
    7 * c + 6 * b for b, c in zip(J5_raw, J6_raw)]
assert all(Q(t, 924) == Q(c, 1716) + Q(3, 13) * Q(b, 462)
           for t, b, c in zip(L, J5_raw, J6_raw))
print("ordinary L6 origin model; monic X-Jacobi pencil parameter 3/13")

