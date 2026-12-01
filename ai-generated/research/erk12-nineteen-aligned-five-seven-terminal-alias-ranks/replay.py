from fractions import Fraction as Q

D = (-1, 20, -120, 300, -330, 132)
H = (-1, 21, -140, 420, -630, 462, -132)
K = (0, -21, 280, -1260, 2520, -2310, 792)
U = (-1, -5, -2, -3, 5, 5)
V = (-2, -2, -6, -3, -2, 3)


def mul(a, b):
    return tuple(sum(a[j] * b[i-j] for j in range(len(a))
                     if 0 <= i-j < len(b))
                 for i in range(len(a)+len(b)-1))


assert mul((1, -1), D) == H
assert K == (0,) + tuple(Q(42*d, i+2) for i, d in enumerate(D))
assert sum(D) == sum(K) == 1
assert H[-1] % 13 and K[-1] % 13 and len(H) == len(K) == 7
assert tuple((u+v) % 13 for u, v in zip(mul(U, H), mul(V, K))) == (1,) + (0,)*11
print("EXACT: both degree-six leaders survive and UH+VK=1 modulo 13")
