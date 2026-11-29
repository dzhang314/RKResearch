from math import prod

p = 59
L = [1, -14, 56, -84, 42]
roots = [x for x in range(p) if sum(v * x**j for j, v in enumerate(L)) % p == 0]
assert roots == [14, 23, 37, 46]
assert L[-1] % p and len(set(roots)) == len(L) - 1
table = []
for a in roots:
    h = [0] + L
    R = [0] * 5
    for j in range(5, 0, -1):
        R[j - 1] = h[j] % p
        h[j - 1] += a * R[j - 1]
    assert h[0] % p == 0
    row = [sum(v * pow(j + 1, -1, p) * pow(x, j + 1, p)
               for j, v in enumerate(R)) % p for x in roots]
    table.append(row)
assert table == [[24, 6, 41, 8], [42, 51, 29, 50],
                 [6, 28, 18, 8], [38, 40, 19, 56]]
assert prod(sum(table, [])) % p == 47
print("Complete mod 59 primitive inventory:", table, "product 47")
