from fractions import Fraction as Q
from functools import cache
from itertools import product

a = (
    (0,0,0,0,0), (1,0,0,0,0), (0,1,0,0,0),
    (1,0,1,0,0), (2,0,1,0,0),
)
b = (1,0,0,1,-1)
s = [[Q(i==j) for j in range(5)] for i in range(5)]
u = [r.copy() for r in s]
s[2][1] = s[2][2] = Q(1,2)
u[2][1], u[2][2] = -1, 2

def rowmult(x,y):
    return tuple(sum(xx*yj for xx,yj in zip(x,col)) for col in zip(*y))

ap = tuple(rowmult(rowmult(r,a),u) for r in s)
bp = rowmult(b,u)
assert all(ap[i][j] == 0 for i,j in product(range(5),repeat=2) if i<=j)
c = tuple(map(sum,a))
assert c == tuple(map(sum,ap))
ba = rowmult(b,a)
assert b[2] == ba[2] == 0
assert sum(b[i]*c[i]*a[i][2] for i in range(5)) == -1

# Represent each rooted tree by the sorted tuple of its root branches.
banks = {1: ((),)}
for n in range(2,8):
    candidates = [(k,t) for k in range(1,n) for t in banks[k]]
    def forests(target, lo=0):
        if target==0:
            yield ()
        for j in range(lo,len(candidates)):
            k,t = candidates[j]
            if k>target: break
            for q in forests(target-k,j):
                yield (t,)+q
    banks[n] = tuple(sorted({tuple(sorted(q)) for q in forests(n-1)}))
assert [len(banks[k]) for k in banks] == [1,1,2,4,9,20,48]

@cache
def weightvec(t,A):
    def v(k):
        z = Q(1)
        for p in t:
            z *= sum(x*y for x,y in zip(A[k],weightvec(p,A)))
        return z
    return tuple(v(k) for k in range(5))

errs = []
for n,trees in banks.items():
    for t in trees:
        x,y = weightvec(t,a),weightvec(t,ap)
        dx = sum(w*v for w,v in zip(bp,y))-sum(w*v for w,v in zip(b,x))
        if dx:
            errs.append((n,t,dx))
assert len(errs)==1 and (errs[0][0],errs[0][-1])==(7,Q(1,2))
print("37 elementary weights agree through order six; first change at order seven: +1/2.")
