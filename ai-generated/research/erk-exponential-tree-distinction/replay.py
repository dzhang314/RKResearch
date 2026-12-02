"""Exact filtration and first-witness checks. Standard library only."""
from math import gcd


def tableau(m, diagonal):
    s = 3*m + 1
    a = [[0]*s for _ in range(s)]
    for level in range(1, m+1):
        first = 3*level - 2
        for j in range(3):
            a[first+j][0] = j+1 if level == 1 else 10*level
            if level > 1:
                a[first+j][first-3:first] = [5+j, 5-2*j, 5+j]
    for i in range(s):
        a[i][i] += diagonal
    return a


def action(a, v):
    return tuple(sum(coef*x for coef, x in zip(row, v)) for row in a)


def product(u, v):
    return tuple(x*y for x, y in zip(u, v))


def contrast(v):
    return v[-3] - 2*v[-2] + v[-1]


def ranks(a, limit):
    """Filtration basis in ascending grade; keep original vectors for generation."""
    s = len(a)
    grades = [[] for _ in range(limit+1)]
    pivots = {}

    def insert(v, grade):
        w = list(v)
        for i in range(s):
            if not w[i]:
                continue
            if i not in pivots:
                pivots[i] = w
                grades[grade].append(v)
                return
            row = pivots[i]
            w = [row[i]*x - w[i]*y for x, y in zip(w, row)]
            common = gcd(*w)
            if common:
                w = [x//common for x in w]

    insert((1,)*s, 0)
    for n in range(1, limit+1):
        for v in grades[n-1]:
            insert(action(a, v), n)
        for i in range(1, n//2+1):
            for u in grades[i]:
                for v in grades[n-i]:
                    insert(product(u, v), n)
    return grades


for m in range(1, 6):
    s = 3*m+1
    g = 2**m-1
    for diagonal in (0, 2):
        a = tableau(m, diagonal)
        bases = ranks(a, 2*g)
        assert all(not contrast(v) for block in bases[:-1] for v in block)
        before = sum(map(len, bases[:-1]))
        assert before == (2 if m == 1 else s-1) and len(bases[-1]) == 1
        v = action(a, (1,)*s)
        for _ in range(1, m):
            v = action(a, product(v, v))
        delta = contrast(product(v, v))
        assert delta == 2**g
        print(f"{s:2} stages  diagonal {diagonal}  ranks {before:2}->{before+1:2}"
              f"  first tree order {2*g+1:2}  contrast {delta}")
