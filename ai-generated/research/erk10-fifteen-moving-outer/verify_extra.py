"""Replay five moment-kernel residue exclusions with exact prime-field arithmetic."""
from itertools import combinations_with_replacement


def multiply_linear(poly, root, p):
    if root is None:
        return poly
    return tuple(((poly[i - 1] if i else 0) -
                  root * (poly[i] if i < len(poly) else 0)) % p
                 for i in range(len(poly) + 1))


def primitive(poly, p):
    return (0,) + tuple(a * pow(i + 1, -1, p) % p
                        for i, a in enumerate(poly))


def rows(c, f, p):
    if c is None:
        # First two rows were rescaled by c^-2; third row was
        # amended by (B/c) times the second, then rescaled by c^-4.
        m, h = (0, 0, 1), (0, 0, 0, 1)
    else:
        a, b = c * (c - 1), c * (210*c**3 - 336*c*c + 168*c - 29) + 2
        m = (0, 0, c*c, -2*c, 1)
        h = (0, -c*a, a-c*b, b)
    return [[sum(a * (pow(i+j+1, -1, p) - pow(i+j+2, -1, p))
                 for i, a in enumerate(poly)) % p for j in range(4)]
            for poly in (primitive(m, p), multiply_linear(m, f, p),
                         multiply_linear(h, f, p))]


def projective_kernel(mat, p):
    pivots = []
    for j in range(4):
        k = len(pivots)
        candidates = [i for i in range(k, 3) if mat[i][j]]
        if not candidates:
            continue
        i = candidates[0]
        mat[i], mat[k] = mat[k], mat[i]
        inv = pow(mat[k][j], -1, p)
        mat[k] = [a * inv % p for a in mat[k]]
        for i in range(3):
            if i != k:
                m = mat[i][j]
                mat[i] = [(a - m*b) % p for a, b in zip(mat[i], mat[k], strict=True)]
        pivots.append(j)
    assert len(pivots) == 3
    k, = set(range(4)) - set(pivots)
    v = [0] * 4
    v[k] = 1
    for i, j in enumerate(pivots):
        v[j] = -mat[i][k] % p
    assert v[3] != 0
    return tuple(a * pow(v[3], -1, p) % p for a in v)


def split_catalogue(p):
    for triple in combinations_with_replacement(range(p+1), 3):
        v = (1,)
        for r in triple:
            v = multiply_linear(v, None if r == p else r, p)
        yield v + (0,) * (4-len(v))


def main():
    cases = (("f", 17, 14), ("c", 53, 38), ("c", 89, 86),
             ("c", 127, 94), ("c", 131, 34))
    for clock, p, value in cases:
        split = set(split_catalogue(p))
        for x in [*range(p), None]:
            c, f = (value, x) if clock == "c" else (x, value)
            mat = rows(c, f, p)
            ker = projective_kernel([r[:] for r in mat], p)
            assert all(sum(a*b for a, b in zip(row, ker, strict=True)) % p == 0 for row in mat)
            assert ker not in split
        print(f"{clock} = {value} mod {p}: all {p+1} projective fibres, rank 3, genuine nonsplit cubic")


if __name__ == "__main__":
    main()
