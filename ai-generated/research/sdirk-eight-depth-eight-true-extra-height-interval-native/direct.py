"""Independent small-graph and ten-row chronology controls, without rank/order hypotheses."""
from itertools import combinations, product


def read(n, edges, b):
    live = {i for i in range(n) if b >> i & 1}
    # Enumerate original paths explicitly. Starts need not be sources and
    # intermediate silent outputs are permitted.
    paths = []
    for j in range(n):
        paths.append((j,))
        paths.extend([p + (j,) for p in paths if (p[-1], j) in edges])
    tails = [p for p in paths if p[-1] in live]
    fore = [max(len(p) - 1 for p in paths if p[-1] == i) for i in range(n)]
    rear = [max((len(p) - 1 for p in tails if p[0] == i), default=-1) for i in range(n)]
    return fore, rear, tails


def check(n, edges, b, brute, c):
    front, rear, paths = read(n, edges, b)
    H = n - 2
    if min(rear) < 0 or max(rear) != H:
        return
    c[0] += 1
    whole = [p for p in paths if len(p) == H + 1]
    present = set(i for p in whole for i in p)
    all_levels = set()
    if brute:
        all_levels = {levels for levels in product(range(H + 1), repeat=n)
                      if all(levels[i] < levels[j] for i, j in edges)}
    for path in whole:
        c[1] += 1
        x, = set(range(n)).difference(path)
        assert all((front[i], rear[i]) == (h, H - h) for h, i in enumerate(path))
        assert (len(present) == n) == (front[x] + rear[x] == H)
        assert front[x] + rear[x] <= H
        actual = set()
        for h in range(H + 1):
            lev = [0] * n
            for t, i in enumerate(path):
                lev[i] = t
            lev[x] = h
            admissible = all(lev[i] < lev[j] for i, j in edges)
            assert admissible == (front[x] <= h <= H - rear[x])
            if admissible:
                actual.add(tuple(lev))
                assert all(lev.count(i) == 1 + int(i == h) for i in range(H + 1))
                assert {i for i in range(n) if lev[i] == h} == {x, path[h]}
        if brute:
            assert actual == all_levels
        c[2] += len(actual)
        c[3] += front[x] + rear[x] < H
        c[4] += b != (1 << n) - 1


def run():
    c = [0] * 5
    for n in range(2, 6):
        upper = list(combinations(range(n), 2))
        for mask in range(1 << len(upper)):
            edges = {e for i, e in enumerate(upper) if mask >> i & 1}
            mandatory = sum(1 << x for x in range(n) if all(i != x for i, _ in edges))
            for b in range(1, 1 << n):
                if b & mandatory == mandatory:
                    check(n, edges, b, True, c)
    print("complete chronological DAGs, 2..5 vertices: graphs+outputs / full walks / placements / slack / not all outputs:", *c)
    c = [0] * 5
    n = 10
    for x in range(n):
        spine = [i for i in range(n) if i != x]
        rail = set(zip(spine, spine[1:]))
        for mask in range(1 << 9):
            edges = rail | {tuple(sorted((i, x))) for j, i in enumerate(spine) if mask >> j & 1}
            sinks = sum(1 << i for i in range(n) if not any(a == i for a, _ in edges))
            for b in (sinks, sinks | 341, (1 << n) - 1):
                check(n, edges, b, False, c)
    print("ten-row rail, every extra position and incident edge subset: graphs+outputs / full walks / placements / slack / not all outputs:", *c)
    assert all(c)


if __name__ == "__main__":
    run()
