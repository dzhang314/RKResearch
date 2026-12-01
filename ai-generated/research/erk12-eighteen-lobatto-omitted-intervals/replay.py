"""Independent rational enclosures of the two genuine Lobatto primitive banks."""
from fractions import Fraction
from itertools import combinations

D = 10**12
ticks = [(84888051860, 84888051861), (265575603264, 265575603265),
         (499999999999, 500000000001), (734424396735, 734424396736),
         (915111948139, 915111948140)]
boxes = [(Fraction(0),)*2] + [(Fraction(a,D), Fraction(b,D)) for a,b in ticks] + [(Fraction(1),)*2]
coeff = [-1, 20, -120, 300, -330, 132]


def eval_exact(p, x):
    t = 0
    for c in reversed(p):
        t = c + x*t
    return t


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    corners = [x*y for x in a for y in b]
    return min(corners), max(corners)


def neg(a):
    return -a[1], -a[0]


def primitive(seq, x):
    z = (Fraction(0),)*2
    pol = [(Fraction(1),)*2]
    for a in seq:
        pol = [add(u, v) for u,v in zip([z]+pol, [mul(neg(a),c) for c in pol]+[z])]
    out = z
    for k, u in reversed(list(enumerate(pol))):
        scaled = mul(u,(Fraction(1,k+2),)*2)
        out = add(scaled, mul(x,out))
    return mul(mul(x,x),out)


assert all(l[1] < r[0] for l,r in zip(boxes,boxes[1:]))
assert all(eval_exact(coeff,a)*eval_exact(coeff,b) < 0 for a,b in boxes[1:-1])
threshold = Fraction(1,100000)
for forward, expected, total in [(False, [11,14,13,12,17,18], 156),
                                  (True, [1,3,3,1,5,9], 40)]:
    counts = []
    vals = []
    for j in range(1,7):
        old = [i for i in (range(6) if forward else range(1,7)) if i != j]
        signs = []
        for k in ([4] if forward else range(4)):
            for subset in combinations(old,k):
                a,b = primitive([boxes[i] for i in subset], boxes[j])
                assert a > threshold or b < -threshold, (forward, j, subset, a, b)
                signs.append(a > threshold)
                vals.append((a,b))
        counts.append(sum(signs))
    assert counts == expected and len(vals) == total
    print("Forward" if forward else "Reverse", total, "strict exact enclosures;", counts, "positive by target.")
print("Magnitude > 1/100000 for every scalar primitive.")
