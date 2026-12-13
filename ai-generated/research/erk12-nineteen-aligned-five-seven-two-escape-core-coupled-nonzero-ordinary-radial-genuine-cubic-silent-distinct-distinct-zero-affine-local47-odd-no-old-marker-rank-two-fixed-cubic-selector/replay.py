from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path

from flint import nmod_poly

base = Path(__file__).resolve().parent.parent
model = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'
rank = base / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-rank-and-filled-filters'

def verifies(path, expected):
    assert sha256(path.read_bytes()).hexdigest() == expected, path

verifies(rank / 'SHA256SUMS', 'd7bb0ea11e66d67648c7cf1f017d45c9042ac4e3f74103c1479759ab2dbd3d82')
verifies(model / 'SHA256SUMS', '7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9')
verifies(model / 'replay.py', '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')

p = 47
def poly(coeffs):
    return nmod_poly(coeffs, p)

def coefficients(f):
    return tuple(int(f[j]) for j in range(f.degree() + 1))

t = poly([0, 1])
C = t**3 - 10*t**2 + 8*t - 7
Q = 528*t**4 - 528*t**3 + 180*t**2 - 24*t + 1
L = -40*t*Q
W = 20*t**2*Q.derivative() - L
N, D = 2*W, W - 4*t*L
assert [coefficients(g % C) for g in (L, W, N, D)] == [
    (2, 8, 20), (9, 29, 4), (18, 11, 8), (13, 3, 18)
]
assert 2*D - N == -8*t*L

def d5(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1

guard = t*d5(2*t)*L*W*D % C
good = C
initial = good.gcd(guard)
while good.degree() > 0:
    g = good.gcd(guard)
    if g.degree() == 0:
        break
    assert (good % g).degree() == -1
    good = good // g
print('rank-two cubic', coefficients(C), 'initial guard gcd', coefficients(initial),
      'saturated support', coefficients(good), flush=True)
if good.degree() <= 0:
    print('no paid rank-two residue support after guard saturation')
    raise SystemExit(0)

src = (model / 'replay.py').read_text()
fence = '\nfac=G.factor()'
assert src.count(fence) == 1
head = src.split(fence, 1)[0]
assert head.rstrip().endswith('G=sqs[0].n.gcd(sqs[1].n)')
values = {'__file__': str(model / 'replay.py')}
exec(compile(head, str(model / 'replay.py'), 'exec'), values)
G, x = values['G'], values['t0']
assert tuple(G.degrees()) == (127, 36)
F = G // x
assert x*F == G and tuple(F.degrees()) == (126, 36)
raw = F.to_dict()
content = reduce(gcd, (int(v) for v in raw.values()), 0)
assert content > 0 and len(raw) <= 127*37
data = {(int(i), int(j)): int(c)//content % p for (i, j), c in raw.items()}
assert any(c != 0 for c in data.values())
print('canonical primitive F bidegree', tuple(F.degrees()), 'terms', len(data), flush=True)

def powers(x, upto):
    acc = [poly([1])]
    for _ in range(upto):
        acc.append(acc[-1]*x % good)
    return acc

tt, nn, dd = powers(t % good, 126), powers(N % good, 36), powers(D % good, 36)
residual = poly([])
for (i, j), a in data.items():
    if a != 0:
        assert 0 <= i <= 126 and 0 <= j <= 36
        residual = (residual + a*tt[i]*nn[j]*dd[36-j]) % good
support = good.gcd(residual)
print('fixed cubic cleared F remainder', coefficients(residual),
      'paid rank-two residue gcd', coefficients(support), flush=True)
