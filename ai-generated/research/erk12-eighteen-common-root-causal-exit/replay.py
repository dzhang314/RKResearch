#!/usr/bin/env python3
"""Exact split-prime witnesses for the fixed anchored five-node model."""
from itertools import product

p = 181
root = [52, 81, 91, 101, 130]
D = [-1, 20, -120, 300, -330, 132]
Dp = [i*a for i,a in enumerate(D) if i]
Dpp = [i*a for i,a in enumerate(Dp) if i]
def ev(v, x):
    return sum(a * pow(x, i, p) for i,a in enumerate(v)) % p
def div(a, b):
    return a * pow(b % p, -1, p) % p
def quot(v, y):
    b = [v[-1]]
    for c in reversed(v[1:-1]):
        b.append((c+y*b[-1]) % p)
    assert (v[0]+y*b[-1]) % p == 0
    return b[::-1]

assert D[-1] % p
assert len(set(root)) == len(D)-1
assert all(x not in (0,1) and ev(D,x)==0 and ev(Dp,x)!=0 for x in root)

H = [[(div(2,x)+div(ev(Dpp,x),2*ev(Dp,x))) % p if x==y
      else div(x*x*ev(Dp,x),y*y*ev(Dp,y)*(x-y)) for y in root] for x in root]
J = [[sum(div(a*pow(x,i+2,p),(i+2)*y*ev(Dp,y))
          for i,a in enumerate(quot(D,y))) % p for y in root] for x in root]
assert all(J[i][j] for i,j in product(range(5),repeat=2))
assert all(sum(H[i][k]*J[k][j] for k in range(5)) % p == (i==j)
           for i,j in product(range(5),repeat=2))

profiles = [[pow(x,j,p) for x in root] for j in range(1,5)] + [
    [div(x*x*ev(Dp,x),pow(x-1,d,p)) for x in root] for d in range(3)]
vtable = []
for omit in range(5):
    i,j,k = [r for r in range(5) if r!=omit][:3]
    row = []
    for v in profiles:
        y = [div(sum(a*b for a,b in zip(ha,v)),vi) for ha,vi in zip(H,v)]
        row.append((div(y[k]-y[i],root[k]-root[i])-
                    div(y[j]-y[i],root[j]-root[i])) % p)
    assert all(row)
    vtable.append(row)
assert vtable == [[160,162,62,143,162,62,143],
                  [125,134,20,87,137,115,93],
                  [126,24,36,48,82,123,164],
                  [1,71,16,142,126,8,71],
                  [1,71,16,142,126,8,71]]
print("PASS: all 35 excluded first-common-switch profiles and 25 nonzero anchored primitive entries mod 181")
