from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import gcd, lcm
import ast
import re
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales",
    "7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection",
    "119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets",
    "a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-on-filled-complete",
    "291b532494b8e249d83a872454adbcb51617f5c7aea4c92b1a54abbd5164b362"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-on-filled-fixed-scale-twelve-f-selector",
    "cf4a79c56b9099fc012a839009a3582c9105a4537b337aaf7d2ea84b521eec8b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target",
    "93b365eaf6c1a15f1b5b6726b6b515e83cfdd9d05f8fea59472c1da2b5a039c0"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
AXIS = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-on-filled-fixed-scale-twelve-f-selector"
RATIONAL = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets"
EXACT_REPLAY = '8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
AXIS_OUTPUT = '46ec133eab3223fc6e7669841ac3c867d1306e6213cdf8a85694777b2a240123'
RATIONAL_OUTPUT = 'fbd401e835bff7d67f8b4808b0d71f6a0da1998832c142770a09a62520feb6f2'
p, t0 = 47, 12

def deadline(sig, frame):
    print('OPEN fixed-t12 resource cap; no complete result',flush=True)
    raise SystemExit(2)

def require(ok, reason):
    if not ok:
        print('OPEN fixed-t12 invariant not paid:',reason,flush=True)
        raise SystemExit(2)

signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)
assert len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
for name,expected in PINS:
    path = base/name
    mf = (path/'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest() == expected,name
    for line in mf.decode().splitlines():
        hx,rel = line.split('  ',1)
        assert sha256((path/rel).read_bytes()).hexdigest() == hx,(name,rel)
old = (base/AXIS/'OBSERVED.txt').read_bytes()
assert sha256(old).hexdigest() == AXIS_OUTPUT
assert sha256((base/RATIONAL/'replay.expected.txt').read_bytes()).hexdigest() == RATIONAL_OUTPUT

from flint import fmpz_mod_poly_ctx
src = base/EXACT/'replay.py'
raw = src.read_bytes()
assert sha256(raw).hexdigest() == EXACT_REPLAY
prefix,marker,_ = raw.decode().partition('\nns=[]\nfor ii in combinations(range(4),3):')
assert marker and 'assert all(z.degrees()==(131,33)' in prefix
env = {'__file__':str(src)}
with redirect_stdout(StringIO()):
    exec(compile(prefix,str(src),'exec'),env)
assert 'ns' not in env
F0 = env['rd'](env['g']['Fcurve']).n
M0 = env['M']
assert F0.degrees() == (126,36) and len(M0) == 4
assert all(len(row) == 3 and all(q.degrees() == (131,33) for q in row) for row in M0)
signal.setitimer(signal.ITIMER_REAL,15)

P = fmpz_mod_poly_ctx(p)
X = P.gen()
pre = 'fixed t=12 specialization in r 36 '
fixed = [a[len(pre):] for a in old.decode().splitlines() if a.startswith(pre)]
assert len(fixed) == 1
Frec = P(list(ast.literal_eval(fixed[0])))
assert Frec.degree() == 36
input_factors = []
for row in old.decode().splitlines():
    if not row.startswith('irreducible r factor '):
        continue
    match = re.match(r'irreducible r factor (\d+) (\d+) (\([^)]*\)) ',row)
    assert match is not None
    d,e = int(match[1]),int(match[2])
    f = P(list(ast.literal_eval(match[3])))
    assert d == f.degree() and e == 1 and f.is_monic()
    input_factors.append(f)
assert [f.degree() for f in input_factors] == [1,1,4,6,24]
assert input_factors[:2] == [X+15,X+35]
product = P(int(Frec[36]))
for f in input_factors:
    assert product.gcd(f).degree() == 0
    product *= f
assert product == Frec
targets = input_factors[2:]

def irreducible(f):
    d = f.degree()
    q = X%f
    for i in range(1,d+1):
        q = q.pow_mod(p,f)
        if i < d and d%i == 0:
            assert (q-X).gcd(f).degree() == 0
    assert q == X%f

for f in targets:
    irreducible(f)

def normalization(polys):
    den = 1
    for f in polys:
        for c in f.to_dict().values():
            den = lcm(den,int(c.denominator))
    co = 0
    for f in polys:
        for c in f.to_dict().values():
            co = gcd(co,int(c.numerator)*(den//int(c.denominator)))
    assert co > 0
    return den,co

tpow = [pow(t0,i,p) for i in range(132)]
def specialize(f,scale):
    den,co = scale
    coeffs = [0]*(f.degrees()[1]+1)
    for (i,j),c in f.to_dict().items():
        n,r = divmod(int(c.numerator)*(den//int(c.denominator)),co)
        assert r == 0
        coeffs[j] = (coeffs[j] + n*tpow[i]) % p
    return P(coeffs)

F = specialize(F0,normalization([F0]))
require(F.degree() == 36 and F.monic() == Frec.monic(),
        'canonical specialized F differs from the pinned fixed fibre')
mscale = normalization([q for row in M0 for q in row])
M = [[specialize(q,mscale) for q in row] for row in M0]
del F0,M0,env
print('fixed prime-47 t=12: canonical degree-36 F matched; pinned support factors 4,6,24 verified',flush=True)

def det3(rows):
    a,b,c = rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))
def co(q):
    return tuple(int(c) for c in q.coeffs())

opened = 0
for f in targets:
    A = [[g%f for g in row] for row in M]
    minors = [det3([A[j] for j in I])%f for I in combinations(range(4),3)]
    if any(q != P(0) for q in minors):
        rank = 3
    else:
        m2 = [(A[i][j]*A[k][l]-A[i][l]*A[k][j])%f
              for i,k in combinations(range(4),2) for j,l in combinations(range(3),2)]
        rank = (2 if any(q != P(0) for q in m2)
                else 1 if any(q != P(0) for row in A for q in row) else 0)
        opened += f.degree()
    print('factor',co(f),'degree',f.degree(),'common M rank',rank,
          'maximal-minor remainders',[co(q) for q in minors],
          'REJECT factor' if rank == 3 else 'OPEN necessary support',flush=True)
print('fixed-t12 geometric open count',opened,'of 34 previously retained geometric residues',flush=True)
if opened == 0:
    print('EMPTY residual support at paid midpoint scale',flush=True)
else:
    print('OPEN residual support only; no lifting or old marker claim',flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
