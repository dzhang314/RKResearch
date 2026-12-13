from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import gcd, lcm
from collections import Counter
import ast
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target",
    "56f641cb948360249f484d930df30523ddebc29a7a0a1595acc8e059ea5e3348"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc",
    "898a5ef5533dd1d00d97c5d4bf0d1e69542c7cdfbabf5bbf91f63868c6c84754"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-simple-factor-coverage",
    "e681950b93426e004749ec505fb9fa7c644f3c4e3d9cc6dc3d7ac439c1075160"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets",
    "a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-capsule-adjugate-support",
    "b031c8ce5b9987eceddad91023abba05974ab8274cc2de9d7e98f59f47564371"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
SIMPLE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-simple-factor-coverage"
EXACT_REPLAY = '8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
SIMPLE_OUTPUT = '0b0294e83bdacab98cc7c3a701d8f3ecdb4a258fa7ba95c493bf7cd4b876697f'
p = 47

def deadline(sig, frame):
    print('OPEN shared quadratic selector cap; no complete result', flush=True)
    raise SystemExit(2)

def require(ok, reason):
    if not ok:
        print('OPEN no full quadratic result:', reason, flush=True)
        raise SystemExit(2)

signal.signal(signal.SIGALRM, deadline)
signal.setitimer(signal.ITIMER_REAL, 145)
assert len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
for name, expected in PINS:
    path = base / name
    mf = (path / 'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest() == expected, name
    for line in mf.decode().splitlines():
        hx, rel = line.split('  ', 1)
        assert sha256((path / rel).read_bytes()).hexdigest() == hx, (name, rel)

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
old_bytes = (base/SIMPLE/'replay.expected.txt').read_bytes()
assert sha256(old_bytes).hexdigest() == SIMPLE_OUTPUT
src = base/EXACT/'replay.py'
raw = src.read_bytes()
assert sha256(raw).hexdigest() == EXACT_REPLAY
prefix, marker, _ = raw.decode().partition('\nns=[]\nfor ii in combinations(range(4),3):')
assert marker and 'assert all(z.degrees()==(131,33)' in prefix
env = {'__file__':str(src)}
with redirect_stdout(StringIO()):
    exec(compile(prefix,str(src),'exec'),env)
assert 'ns' not in env
exactF = env['rd'](env['g']['Fcurve']).n
exactM = env['M']
assert exactF.degrees() == (126,36)
assert len(exactM) == 4 and all(len(row) == 3 for row in exactM)
assert all(q.degrees() == (131,33) for row in exactM for q in row)
signal.setitimer(signal.ITIMER_REAL, 20)

P = fmpz_mod_poly_ctx(p)
ht = P([38,7,1])
x0 = P.gen()
assert (x0.pow_mod(p,ht)-x0).gcd(ht).degree() == 0
assert x0.pow_mod(p*p,ht) == x0
u0 = P([-1,20,-110,176])
assert u0 == ht*(x0+10)*u0[3]
K = fq_default_ctx(modulus=ht,var='a',fq_type='FQ_NMOD')
R = fq_default_poly_ctx(K)
a = K.gen()
b = a**p
zero, one = K(0), K(1)
x, z = R.gen(), R(0)
assert a != b and b**p == a
assert a+b == -K(7) and a*b == K(38)
at,bt = [one],[one]
for _ in range(131):
    at.append(at[-1]*a)
    bt.append(bt[-1]*b)

def frob(q):
    return R([c**p for c in q.coeffs()])

def normalization(qs):
    den = 1
    for q in qs:
        for c in q.to_dict().values():
            den = lcm(den,int(c.denominator))
    co = 0
    for q in qs:
        for c in q.to_dict().values():
            co = gcd(co,int(c.numerator)*(den//int(c.denominator)))
    assert co > 0
    return den,co

def specialize(q,scale):
    den,co = scale
    n = q.degrees()[1]
    u,v = [zero for _ in range(n+1)],[zero for _ in range(n+1)]
    for (i,j),c in q.to_dict().items():
        value,rem = divmod(int(c.numerator)*(den//int(c.denominator)),co)
        assert rem == 0
        if value%p:
            d = K(value%p)
            u[j],v[j] = u[j]+d*at[i],v[j]+d*bt[i]
    A,B = R(u),R(v)
    assert frob(A) == B
    return A

fm = normalization([exactF])
mm = normalization([c for row in exactM for c in row])
F = specialize(exactF,fm)
c0,ls = specialize(exactM[0][1],mm),[specialize(row[0],mm) for row in exactM]
require(F.degree() == 36, 'canonical F leader is not a unit in the fixed quadratic')
D = [R([K(c)/K(132)]) for c in (-1,20,-120,300,-330)]

def reconstruct(c,B):
    L = [c+D[1]*B[3],*B]
    def timesZ(V):
        return [(V[j-1] if j else z)-V[4]*D[j] for j in range(5)]
    ZL = timesZ(L)
    Z2L = timesZ(ZL)
    return [[L[j],ZL[j],Z2L[j]] for j in range(1,5)]

M = reconstruct(c0,ls)
for i in range(4):
    for j in range(3):
        if j == 0 or (i,j) == (0,1):
            assert M[i][j] == (ls[i] if j == 0 else c0)
        else:
            assert specialize(exactM[i][j],mm) == M[i][j],(i,j)
del exactF,exactM,env
print('fixed quadratic t=(38,7,1) mod47; canonical F degree 36; exact Frobenius conjugacy and five-entry recombination checked', flush=True)

header = 't factor x^2 + 7*x + 38 r factor table '
tables = [s[len(header):] for s in old_bytes.decode().splitlines() if s.startswith(header)]
assert len(tables) == 1
old_rows = ast.literal_eval(tables[0])
assert [row[1] for row in old_rows] == [1,1,2,2,3,4]
assert all(row[2] == 1 and row[3] != '0' and row[4][0] == 'rank3' for row in old_rows)

def read_old_factor(text,u):
    names = {'x':x,'u':R([u])}
    def operate(t):
        if isinstance(t,ast.Name) and t.id in names:
            return names[t.id]
        if isinstance(t,ast.Constant) and type(t.value) is int:
            return R(t.value)
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):
            return -operate(t.operand)
        if isinstance(t,ast.BinOp):
            lhs = operate(t.left)
            if isinstance(t.op,ast.Pow):
                assert isinstance(t.right,ast.Constant) and type(t.right.value) is int
                assert 0 <= t.right.value <= 4
                return lhs**t.right.value
            rhs = operate(t.right)
            if isinstance(t.op,ast.Add):
                return lhs+rhs
            if isinstance(t.op,ast.Sub):
                return lhs-rhs
            if isinstance(t.op,ast.Mult):
                return lhs*rhs
        raise ValueError('unexpected syntax in pinned factor table')
    return operate(ast.parse(text.replace('^','**'),mode='eval').body)

def old_factors(u):
    return [read_old_factor(text,u) for text,_,_,_,_ in old_rows]

def irreducible(f):
    d = f.degree()
    assert d >= 1 and f.is_monic()
    y = x%f
    for j in range(1,d+1):
        y = y.pow_mod(p*p,f)
        if j < d and d%j == 0:
            assert (y-x).gcd(f).degree() == 0
    assert y == x%f

fs,cs = old_factors(a),old_factors(b)
assert [f.degree() for f in fs] == [1,1,2,2,3,4]
assert [frob(f) for f in fs] == cs
G,Gconj = R(1),R(1)
for fi,gi in zip(fs,cs):
    irreducible(fi)
    assert G.gcd(fi).degree() == 0
    G,Gconj = G*fi,Gconj*gi
assert G.degree() == 13 and G.gcd(G.derivative()).degree() == 0 and frob(G) == Gconj

def quotient(f,label):
    q,rem = divmod(f,G)
    require(rem == z, 'old exclusion divisor does not divide '+label)
    assert q*G == f and frob(q)*Gconj == frob(f)
    return q

F1 = quotient(F,'canonical F')
c1 = quotient(c0,'capsule M[1,1]')
B1 = [quotient(b,'capsule first-column row '+str(j+1)) for j,b in enumerate(ls)]
M1 = reconstruct(c1,B1)
assert F1.degree() == 23 and all(e.degree() <= 20 for row in M1 for e in row)
assert all(M1[i][j]*G == M[i][j] for i in range(4) for j in range(3))
print('pinned exclusion divisor degree 13, squarefree factors 1,1,2,2,3,4; original and conjugate multiply-back passed; 26 geometric residues already covered', flush=True)

def det3(rows):
    a,b,c = rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

min3 = [det3([M1[j] for j in js]) for js in combinations(range(4),3)]
H = F1
for q in min3:
    H = H.gcd(q)
assert 0 <= H.degree() <= 23
Hconj = frob(F1)
M1conj = [[frob(q) for q in row] for row in M1]
for ii,q in zip(combinations(range(4),3),min3):
    v = det3([M1conj[i] for i in ii])
    assert v == frob(q)
    Hconj = Hconj.gcd(v)
assert Hconj.monic() == frob(H.monic())
if H.degree():
    H = H.monic()
    _,factors = H.factor()
else:
    H,factors = R(1),[]

def sc(v):
    cc = list(v.to_list())
    assert len(cc) <= 2
    return tuple(([int(v)%p for v in cc]+[0,0])[:2])
def co(q):
    return tuple(sc(v) for v in q.coeffs())

factors = sorted(factors,key=lambda pair:(pair[0].degree(),co(pair[0])))
Pcheck,Hred,removed,live = R(1),R(1),R(1),R(1)
cnt = Counter()
for f,e in factors:
    irreducible(f)
    assert e > 0 and Hred.gcd(f).degree() == 0
    Pcheck,Hred = Pcheck*f**e,Hred*f
    d = f.gcd(G).degree()
    assert d in (0,f.degree())
    if d:
        removed *= f
        continue
    live *= f
    assert all(q%f == z for q in min3)
    bs = [M1[i][j]*M1[k][l]-M1[i][l]*M1[k][j]
          for i,k in combinations(range(4),2) for j,l in combinations(range(3),2)]
    rank = (2 if any(q%f != z for q in bs)
            else 1 if any(q%f != z for row in M1 for q in row)
            else 0)
    cnt[rank] += f.degree()
    print('OPEN residual irreducible r factor',co(f),'multiplicity before radical',e,
          'common M residue rank',rank,flush=True)
assert Pcheck == H and removed == Hred.gcd(G).monic()
assert Hred == removed*live and live.gcd(G).degree() == 0
print('residual ledger: gcd degree',H.degree(),'radical degree',Hred.degree(),
      'old factors removed degree',removed.degree(),'remaining degree',live.degree(),
      'geometric counts by rank across both t conjugates',sorted((r,2*n) for r,n in cnt.items()),flush=True)
if live.degree() == 0:
    print('EMPTY residual support on both paid quadratic scale fibres',flush=True)
else:
    print('OPEN residual support only; no root asserted to lift',flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
