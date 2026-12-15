#!/usr/bin/env python3
"""Check the two polynomial-minor pairs over F_13; tableau steps are written."""
from itertools import permutations

p = 13

def add(a, b):
    c = [0] * max(len(a), len(b))
    for poly in (a, b):
        for i, x in enumerate(poly): c[i] = (c[i]+x) % p
    while c and c[-1] == 0: c.pop()
    return c

def mul(a, b):
    c = []
    for i, x in enumerate(a): c = add(c, [0]*i + [x*y for y in b])
    return c

def scaled(a, k): return [k*x % p for x in a]

def minor(rows, m):
    ans = []
    for seq in permutations(range(3)):
        term = [(-1)**sum(seq[i] > seq[j] for i in range(3) for j in range(i+1,3))]
        for i,j in zip(rows,seq): term = mul(term,m[i][j])
        ans = add(ans,term)
    return ans

def rem(a,b):
    while a and len(a) >= len(b):
        a=add(a,[0]*(len(a)-len(b)) + scaled(b,-a[-1]*pow(b[-1],-1,p)))
    return a

# F=40 X^4−118 x X^3+126 x^2 X^2−57 x^3 X+9 x^4.
coeff = [40,-118,126,-57,9]
expected = [
    [[1,3,10,2,7,3,1,12,11,11,8,8,3], [5,4,10,8,4,12,0,12,0,5,4,9,1]],
    [[3,4,8,4,4,6,3,1,10,7,11,2,3], [11,1,5,3,0,7,0,8,12,9,6,2,6]],
]
for e in (0,1):
    m = [[[s*pow((j+k+5+e-i)*(j+k+6+e-i),-1,p)%p for i,s in enumerate(coeff)]
           for k in range(3)] for j in range(4)]
    a,b=minor((0,1,2),m),minor((0,1,3),m)
    assert [a[::-1],b[::-1]] == expected[e]
    while b: a,b=b,rem(a,b)
    assert len(a)==1 and a[0]!=0
    print(f'eps={e} mod 13: both degrees 12; gcd degree 0')
