from itertools import permutations

n = 5


def mul(a, b):
    return tuple(sum(a[i]*b[k-i] for i in range(len(a))
                     if 0 <= k-i < len(b)) for k in range(len(a)+len(b)-1))


def pad(x):
    assert len(x) <= n
    return x + (0,) * (n-len(x))


M = [[(6,), (0,4), (0,0,3)],
     [(20,-30), (15,-20), (12,-15)],
     [(15,-20), (12,-15), (10,-12)]]
terms = []
for p in permutations(range(3)):
    sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
    terms.append(tuple(sign*x for x in pad(mul(mul(M[0][p[0]], M[1][p[1]]),M[2][p[2]]))))
det = tuple(sum(t[k] for t in terms) for k in range(n))
assert det == (36,-200,435,-420,150)
s0, s1 = pad(mul((25,-84,60),(25,-84,60))), pad(mul((-25,32),(-25,32)))
assert tuple(192*c for c in det) == tuple(8*s0[k]+3*s1[k]+(37 if not k else 0) for k in range(n))
print("EXACT: cubic-moment determinant numerator has the stated integer SOS and positive residual 37")
