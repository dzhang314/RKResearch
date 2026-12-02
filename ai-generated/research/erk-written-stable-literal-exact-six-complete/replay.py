"""Exact QQ checks of the three model-node mark ratios."""
from fractions import Fraction as F

D = tuple(map(F, (-1, 20, -120, 300, -330, 132)))


def trimmed(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return tuple(f)


def times(a, b):
    if not a or not b:
        return ()
    r = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return trimmed(r)


def minus(a, b):
    r = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] -= x
    return trimmed(r)


def remainder(f):
    f = trimmed(f)
    while len(f) >= len(D):
        q = (F(0),)*(len(f)-len(D)) + (f[-1]/D[-1],)
        f = minus(f, times(q, D))
    return f


def integral(f):
    return (F(0),) + tuple(x/(i+1) for i, x in enumerate(f))


def evaluate(f, x):
    result = F(0)
    for coefficient in reversed(f):
        result = x*result + coefficient
    return result


Dprime = tuple(i*x for i, x in enumerate(D) if i)
U = (F(0), F(0)) + Dprime
Xminus1 = (F(-1), F(1))
# Anchored degree-five polynomials representing a nonzero scalar
# multiple of (X-1)U, U and U/(X-1), respectively, on the D roots.
models = [
    (0, -5, 70, -280, 420, -210),
    (0, 5, -80, 360, -600, 330),
    (0, -20, 360, -1800, 3300, -1980),
]
target = [times((F(2),), times(Xminus1, U)), U, U]
factor = [(F(1),), (F(1),), Xminus1]
ratio = [(F(7, 60), -F(1, 5)), (F(1, 6), -F(1, 6)), (F(1, 2), -F(1, 2))]

for i, model in enumerate(models):
    f = tuple(map(F, model))
    assert f[0] == 0 and len(f) == 6 and f[-1] != 0
    assert remainder(minus(times(factor[i], f), target[i])) == ()
    assert remainder(minus(integral(f), times(ratio[i], f))) == ()
    root = -ratio[i][0]/ratio[i][1]
    assert evaluate(D, root) != 0
    print("profile", i, "ratio", *ratio[i], "root", root)
assert evaluate(D, F(7, 12)) == F(1811, 20736)
assert evaluate(D, F(1)) == 1
print("D(7/12)", evaluate(D, F(7, 12)))
print("D(1)", evaluate(D, F(1)))
