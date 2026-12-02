"""Direct p-adic evaluation of the archived coefficient representation."""
import csv
import gzip
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

DIR = Path(__file__).absolute().parent.parent / 'sdirk-nine-thirteen-real-upper'
archive = json.loads(gzip.decompress((DIR / 'tableau.json.gz').read_bytes()))
degree_eight, cubic = archive['field']
assert len(degree_eight) == 9 and len(cubic) == 4
assert archive['clock_blocks'][0] == [[[1], [1], [1]]]
assert archive['clock_blocks'][2][1] == [[1, 6], [1, -1], [1]]


def evaluate(poly, x, modulus):
    acc = 0
    for coefficient in reversed(poly):
        acc = (acc*x + coefficient) % modulus
    return acc


def lift(poly, residue, p, need):
    derivative = evaluate([i*a for i, a in enumerate(poly) if i], residue, p)
    assert derivative and evaluate(poly, residue, p) == 0
    modulus = p
    while modulus < need:
        err = evaluate(poly, residue, modulus*p)
        assert err % modulus == 0
        residue += modulus*((-err//modulus)*pow(derivative, -1, p) % p)
        modulus *= p
        assert evaluate(poly, residue, modulus) == 0
    return residue


def element(arr, p, q, z):
    denominator = lcm(*(r[0] for r in arr))
    unit, scale = denominator, 1
    while unit % p == 0:
        unit //= p
        scale *= p
    modulus = p*scale
    Q, Z = lift(degree_eight, q, p, modulus), lift(cubic, z, p, modulus)
    num = sum(evaluate(c, Q, modulus)*(denominator//d)*pow(Z, i, modulus)
              for i, (d, *c) in enumerate(arr)) % modulus
    assert num % scale == 0
    return num//scale * pow(unit, -1, p) % p


rows = [(37, 30, 7), (43, 38, 25), (43, 38, 27), (43, 38, 40), (103, 93, 56)]
masks = []
for p, q, z in rows:
    discs = []
    for block in archive['clock_blocks']:
        if len(block) == 2:
            a, b = (element(x, p, q, z) for x in block)
            discs.append((b*b-4*a) % p)
    assert len(discs) == 5 and all(discs)
    mask = sum((pow(delta, (p-1)//2, p) == p-1) << i for i, delta in enumerate(discs))
    masks.append(mask)
    print(p, q, z, discs, mask)
assert masks == [23, 29, 21, 25, 22]
span = {0}
for m in masks:
    span |= {x ^ m for x in span}
assert len(span) == 32
print('Nonsquare masks have rank five.')

with (DIR / 'real-tableau.csv').open() as f:
    table = list(csv.DictReader(f))
error = Fraction(1, 2*10**18)  # table.py certifies correct rounding
abscissae = sorted(Fraction(r['c']) for r in table)
assert len(abscissae) == 13
assert min(b-a for a, b in zip(abscissae, abscissae[1:])) > Fraction('0.00434') + 2*error
assert abs(Fraction(table[-1]['b'])) > error
assert min(abs(Fraction(table[-1][f'a{i}'])) for i in range(2, 13)) > Fraction('0.0000404') + error
assert abs(Fraction(table[1]['a1'])) > error
print('All 13 abscissae are distinct; the specified observable entries are nonzero.')
