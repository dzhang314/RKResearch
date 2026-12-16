"""Integer audit of complementary DIRK word counts, not a proof of the rank lemmas."""
from math import isqrt
import sys


def k(j):
    # Largest k >= 0 such that 2*k*k+k <= j.
    return (isqrt(8*j + 1) - 1)//4


def losses(p, z):
    """The nullity-only hybrid bound, replayed in two ways."""
    q, v = p//2, (p-1)//2
    B = [0, 0, 0, 1]
    for j in range(4, q+1):
        B.append(max(B[j-1]+k(j), B[j-2]+j-1-z))

    def closed(n):
        return (sum(k(i) for i in range(3, n+1)) +
                sum(max(0, i-1-z-k(i)-k(i-1)) for i in range(n, 3, -2)))

    assert B[q] == closed(q) and B[v] == closed(v)
    return v+2+B[q]+B[v]


def counts(p, Z):
    """Physical zero count: simple formula and merged chronological bound."""
    assert p >= 4 and Z >= 0
    q, v, r = p//2, (p-1)//2, p % 2
    b, m = 1+r, (q-2)//2
    assert q+v == p-1 and v-b == q-2
    F, R = [], []
    simple = merged = v+2
    for i in range(m):
        h, l = 2+2*i, v-2-2*i
        assert 2 <= h < h+2 <= q and b <= l < l+2 <= v
        assert h+l == v and 2*v + (1-r) == p-1
        F.extend((h+1, h+2))
        R.extend((l+2, l+1))
        assert h+l+max(h, l) <= p-2
        credit = (h+1)+(l+1)-Z
        simple += max(0, credit)
        merged += max(credit, k(h+1)+k(h+2)+k(l+1)+k(l+2))
    if (q-2) % 2:
        F.append(q)
        R.append(b+1)
        merged += k(q)+k(b+1)
    assert F == list(range(3, q+1)) and R == list(range(v, b, -1))
    assert simple == v+2+m*max(0, v+2-Z)
    ordinary = v+2+sum(k(i) for i in F+R)
    by_layer = v+2+sum(p+1-2*(2*i*i+i) for i in range(1, k(q)+1))
    assert ordinary == by_layer and merged >= max(ordinary, simple)
    return ordinary, simple, merged


def unpaired(a, b, Z):
    """Independent best sequence of chronological and isolated two-grade steps."""
    assert a <= b
    old, now = 0, 0
    for j in range(a+1, b+1):
        single = now+k(j)
        old, now = now, max(single, old+j-1-Z) if j >= a+2 else single
    return now


def block(p, Z, a, b, m):
    """m disjoint increments in each flag starting at a,b; pair in opposite order."""
    q, v = p//2, (p-1)//2
    assert 2 <= a <= a+2*m <= q and 1+p%2 <= b <= b+2*m <= v
    d = a+b+2*m-2
    for i in range(m):
        h, l = a+2*i, b+2*(m-1-i)
        assert h+l == d and max(h, l) <= p-2-d
    return (v+2, unpaired(2, a, Z), unpaired(1+p%2, b, Z),
            m*(d+2-Z), unpaired(a+2*m, q, Z), unpaired(b+2*m, v, Z))


def grid(p, Z, solo=None, gain=k):
    """Best monotone interleaving with pair charge Z and optional solo charge."""
    if solo is None:
        solo = Z
    q, v, b = p//2, (p-1)//2, 1+p%2
    D = [[0]*(v+1) for _ in range(q+1)]
    for i in range(q, 1, -1):
        for j in range(b, v+1):
            choices = [0]
            if i < q:
                choices.append(gain(i+1)+D[i+1][j])
            if j > b:
                choices.append(gain(j)+D[i][j-1])
            if i+2 <= q:
                choices.append(i+1-solo+D[i+2][j])
            if j-2 >= b:
                choices.append(j-1-solo+D[i][j-2])
            if i+2 <= q and j-2 >= b and i+j-2+max(i, j-2) <= p-2:
                choices.append(i+j-Z+D[i+2][j-2])
            D[i][j] = max(choices)
    return v+2+D[2][v]


def asymptotic(p, Z, ordinary):
    """Integer replay of the schedule with 9/16 pair-credit coefficient."""
    H, v = (p-2)//3, (p-1)//2
    d = min(2*H+2-Z, H//2-2)
    if d <= 0:
        return
    a, b = d//2, (d+4)//8
    pairs = [(H, H)]
    for i in range(1, a+1):
        pairs.extend(((H-4*i, H+2*i), (H+2*i, H-4*i)))
    pairs.extend((H-4*j+2, H-4*j+2) for j in range(1, b+1))
    for starts in zip(*pairs):
        assert len(set(starts)) == len(pairs)
        assert all(2 <= h <= v-2 and (h-H) % 2 == 0 for h in starts)
    assert all(h+l+max(h, l) <= p-2 for h, l in pairs)
    low = sum(h+l+d-2*H for h, l in pairs)
    assert low == (d*d+1)//2+b*d-4*b*b
    assert 16*(low+1) >= 9*d*d
    paired = sum(h+l+2-Z for h, l in pairs)
    removed = sum(k(h+1)+k(h+2) for pair in pairs for h in pair)
    assert ordinary-removed+paired >= ordinary-4*len(pairs)*k(p//2)+low


def verify_support():
    """Exhaust small coefficient supports for the interval-union and Cauchy budgets."""
    for L in range(10):
        for mask in range(1, 2**(L+1)):
            J = [j for j in range(L+1) if (mask >> j) & 1]
            t = len(J)
            exps = {n+1+j for n in range(t-1, L+1) for j in J}
            assert len(exps) >= L+1
            for h in range(L+1):
                p = h+max(J)+L+2
                assert max(J)+t <= p and max(exps)+h+1 == p


def local_squares():
    """Audit the fixed run charges and the conditional order-256 grid counts."""
    p, Z, run = 256, 78, 40
    square_loss = max(min(j, 2) + min(run-j, 2) for j in range(run+1))
    pair = Z-run+square_loss
    solo = Z-run+1
    assert (pair, solo) == (42, 39)
    for a, b, expected in ((Z, Z, 3808), (Z, solo, 4257),
                           (pair, pair, 5750), (pair, solo, 5752)):
        actual = grid(p, a, b)
        assert actual == expected, (p, a, b, actual, expected)
        print("local squares grid", p, a, b, actual)
    assert losses(p, solo) == 4257


def two_slack_local_squares():
    """Replay the same grid with the native single-grade thresholds through 128."""
    def gain(j):
        assert 0 <= j <= 128
        return sum(d <= j for d in (3, 8, 18, 33, 52, 75, 102))

    for pair, solo, expected in ((78, 78, 3816), (42, 39, 5757)):
        actual = grid(256, pair, solo, gain=gain)
        assert actual == expected, (pair, solo, actual, expected)
        print("two-slack local squares grid", 256, pair, solo, actual)


if __name__ == "__main__":
    if sys.argv[1:] == ["--two-slack-local-squares"]:
        two_slack_local_squares()
        raise SystemExit
    if sys.argv[1:] == ["--local-squares"]:
        local_squares()
        raise SystemExit
    verify_support()
    assert [k(i) for i in (0, 1, 2, 3, 9, 10, 20, 21)] == [0, 0, 0, 1, 1, 2, 2, 3]
    for p in range(4, 513):
        for z in sorted({0, 1, p//4, max(0, p//2-2), p//2, p}):
            ordinary, simple, merged = counts(p, z)
            assert losses(p, z) >= ordinary
            if p <= 54:
                assert grid(p, z) >= max(merged, losses(p, z))
            if p >= 14:
                asymptotic(p, z, ordinary)
    assert [counts(p, p)[0] for p in range(4, 13)] == [3, 4, 5, 7, 8, 10, 11, 13, 14]
    assert counts(256, 78) == (1312, 3342, 3342)
    assert losses(256, 78) == 1968
    assert block(256, 78, 24, 25, 46) == (129, 41, 44, 2898, 264, 220)
    for p, z, a, b, m, expected in ((256, 78, 24, 25, 46, 3596),
                                     (255, 78, 27, 27, 44, 3561),
                                     (256, 100, 30, 30, 42, 2375),
                                     (256, 128, 62, 62, 18, 1486)):
        parts = block(p, z, a, b, m)
        assert sum(parts) == expected
        print("paired interval", p, z, parts, "total", expected)
    for p, z, expected in ((256, 16, 7269), (256, 78, 3808), (255, 78, 3765),
                           (256, 100, 2711), (256, 128, 1562)):
        result = grid(p, z)
        print("grid", p, z, result)
        assert result == expected
    print("p Z ordinary nullity-only simple paired+chronological")
    for p, z in [(p, 0) for p in range(4, 13)] + [(256, z) for z in (0, 16, 76, 78, 96, 100, 108, 128)]:
        ordinary, simple, merged = counts(p, z)
        print(p, z, ordinary, losses(p, z), simple, merged)
