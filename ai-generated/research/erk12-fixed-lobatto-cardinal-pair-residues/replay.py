"""Exact prime-field arithmetic, verified by direct product and Horner routes."""
from fractions import Fraction
from math import prod

p = 181
labels = [167, 13, 66, 119, 146]
expected = [[32,135,106,34,59],[4,180,117,130,144],[175,123,119,114,100],
            [26,3,141,144,138],[103,99,147,118,80]]
assert all(p % n for n in range(2,14))
rates = [210, 140, 105, 84, 70]
scaled = [-132**4, 20*132**3, -120*132**2, 300*132, -330, 1]
def value(a, t):
    return sum(x * t**i for i, x in enumerate(a))
def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % p
    return c
def product_except(g):
    result = [1]
    for x in labels:
        if x != g:
            result = mul(result, [-x, 1])
    return result
def synth_except(g):
    c = [1]
    for a in reversed(scaled[1:-1]):
        c.append((a + g*c[-1]) % p)
    return c[::-1]
def matrix(quotient):
    return [[sum(a*b*t**(j+2) for j, (a,b) in enumerate(zip(rates, quotient(g)))) % p
             for t in labels] for g in labels]
assert len(set(labels)) == 5 and 0 not in labels
assert all(value(scaled, x) % p == 0 for x in labels)
assert all(product_except(g) == synth_except(g) for g in labels)
assert matrix(product_except) == matrix(synth_except) == expected
assert all(x != 0 for row in expected for x in row)
D = [-1,20,-120,300,-330,132]
windows = [Fraction(i,5) for i in range(6)]
read = [value(D, t) for t in windows]
assert all(a*b < 0 for a,b in zip(read,read[1:]))
print("all 25 primitive residue guards:",expected)
print("literal real sign samples at k/5:",read)
