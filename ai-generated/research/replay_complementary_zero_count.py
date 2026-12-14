"""Integer audit of complementary DIRK word counts, not a proof of the rank lemmas."""
from math import isqrt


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
        credit = (h+1)+(l+1)-Z-r
        simple += max(0, credit)
        merged += max(credit, k(h+1)+k(h+2)+k(l+1)+k(l+2))
    if (q-2) % 2:
        F.append(q)
        R.append(b+1)
        merged += k(q)+k(b+1)
    assert F == list(range(3, q+1)) and R == list(range(v, b, -1))
    assert simple == v+2+m*max(0, v+2-r-Z)
    ordinary = v+2+sum(k(i) for i in F+R)
    by_layer = v+2+sum(p+1-2*(2*i*i+i) for i in range(1, k(q)+1))
    assert ordinary == by_layer and merged >= max(ordinary, simple)
    return ordinary, simple, merged


if __name__ == "__main__":
    assert [k(i) for i in (0, 1, 2, 3, 9, 10, 20, 21)] == [0, 0, 0, 1, 1, 2, 2, 3]
    for p in range(4, 513):
        for z in sorted({0, 1, p//4, max(0, p//2-2), p//2, p}):
            ordinary, simple, merged = counts(p, z)
            assert losses(p, z) >= ordinary
    assert [counts(p, p)[0] for p in range(4, 13)] == [3, 4, 5, 7, 8, 10, 11, 13, 14]
    assert counts(256, 78) == (1312, 3342, 3342)
    assert losses(256, 78) == 1968
    print("p Z ordinary nullity-only physical-only merged")
    for p, z in [(p, 0) for p in range(4, 13)] + [(256, z) for z in (0, 16, 76, 78, 96, 100, 108, 128)]:
        ordinary, simple, merged = counts(p, z)
        print(p, z, ordinary, losses(p, z), simple, merged)
