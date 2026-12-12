from itertools import combinations
from math import comb

p = 107
z = (0, 0)
one = (1, 0)

def scalar(x):
    return (x % p, 0)

def add(a, b):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

def mul(a, b):
    return ((a[0] * b[0] + 2 * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p)

def scale(a, x):
    return mul(a, scalar(x))

def eval_poly(poly, a):
    value = z
    for coeff in reversed(poly):
        value = add(mul(value, a), scalar(coeff))
    return value

# Shifted Legendre L7 has coefficients (-1)^(7+j) binom(7,j) binom(7+j,j).
numerators = [(j + 1) * (-1)**(8 + j) * comb(7, j + 1)
              * comb(8 + j, j + 1) for j in range(7)]
assert all(n % 56 == 0 for n in numerators)
deriv = tuple(n // 56 for n in numerators)
assert deriv == (1, -27, 225, -825, 1485, -1287, 429)
assert deriv[-1] % p != 0 and pow(2, (p - 1) // 2, p) == p - 1
roots = [(23, 0), (24, 0), (84, 0), (85, 0), (54, 9), (54, 98)]
assert len(roots) == len(set(roots)) == 6 and one not in roots
assert all(eval_poly(deriv, u) == z for u in roots)
assert eval_poly(deriv, one) != z

print("p=107 modulus=Z^2-2 derivative_degree=6 unit_lead=yes distinct_roots=6 endpoint_distinct=yes")
print("derivative=" + ",".join(map(str, deriv)))
kept = []
count = 0
for i, j in combinations(range(6), 2):
    r, ell = add(roots[i], roots[j]), mul(roots[i], roots[j])
    S, P, Q = add(one, r), add(r, ell), ell
    main = add(mul(S, mul(P, P)),
               mul(add(scale(P, 27), scale(mul(S, S), -12)), Q))
    r2 = mul(r, r)
    independently = add(
        add(mul(r2, S),
            mul(add(add(scale(r2, -10), scale(r, 5)), scalar(-12)), ell)),
        mul(add(r, scalar(28)), mul(ell, ell)))
    assert main == independently
    print(f"{i},{j}: {main[0]},{main[1]}")
    count += 1
    if main == z:
        kept.append((i, j))
assert count == 15
print(f"endpoint_roles={count} dual_agreements={count} zero_roles={len(kept)}")
print("survivors=" + ";".join(f"{i},{j}" for i, j in kept))
