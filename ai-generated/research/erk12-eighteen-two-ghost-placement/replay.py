from fractions import Fraction as Q


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x*y
    return out


def at(p, x):
    return sum(a*x**i for i, a in enumerate(p))


# The two moments for the unit-weighted factor (1-X).
mu = [Q(1, (j+1)*(j+2)) for j in range(4)]
assert mu[0]*mu[2] - mu[1]**2 == Q(1, 72)
f = [1, -8, 10]
assert dot(f, mu) == dot(f, mu[1:]) == 0
assert [a-b for a, b in zip(f, f[::-1])] == [-9, 0, 9]
assert at(f, 1) == 3 and at(f, -1) == 19
print("Anchored two-by-two Gram, monic quadratic factor and reciprocal gate verified.")

# The first two anchored reverse primitives, normalized by the first
# nonzero dormant clock. P is the polynomial 10 P_1.
p = [3, -12, 10]
assert dot(p, [Q(1, j+2) for j in range(3)]) == 0
assert dot(p, [Q(1, j+3) for j in range(3)]) == 0
assert Q(1, 2)*Q(1, 4) - Q(1, 3)**2 == Q(1, 72)
assert at(p, 1) == 1
integrand = mul([0, -1, 1], p)
primitive20 = [0, 0, -3, 10, -11, 4]
assert [j*primitive20[j] for j in range(1, 6)] == [2*c for c in integrand]
assert primitive20 == mul([0, 0, 1, -2, 1], [-3, 4])
assert Q(2, 3)**2 != Q(1, 2)
for q in (1, 2):
    assert Q(1, q+2)-Q(1, q+1) == -Q(1, (q+1)*(q+2))
print("First/next dormant primitive, one-predecessor gate and both actual pole guards verified.")
