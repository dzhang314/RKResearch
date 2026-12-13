from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import gcd, lcm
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-twelve-even-coordinate-support-selector",
    "be817a31deb4fe67ddc24e206b5e66e484e8991e9595d204e749fbb8406cbdfb"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets",
    "a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-marker-complement-and-reverse",
    "4c524126f942b8f544fd60e096fe9005d444e8ef1b4bbf711c6c06fc2183355d"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-projective-nonintegral-r-narrowing",
    "1a8182d5bd42fe57aa7252586fc40eba6c3379a4c261d12769df5e5698719cf4"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target",
    "93b365eaf6c1a15f1b5b6726b6b515e83cfdd9d05f8fea59472c1da2b5a039c0"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
MID = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-twelve-even-coordinate-support-selector"
NARROW = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-projective-nonintegral-r-narrowing"
EXACT_REPLAY = '8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
MID_RECEIPT = '6f5bbcfb699eaa4c995d3701e9d9d16398bc11f46e9a686c883567fbaa49508e'
NARROW_OUTPUT = '4a29f1d66840323c65a05105ca18f59ef08eb39ecdfec486fd02f3d1dac62af7'
p = 47

def deadline(sig, frame):
    print('OPEN fixed filled-marker selector cap; no complete result',flush=True)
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
mid = (base/MID/'receipt.log').read_bytes()
assert sha256(mid).hexdigest() == MID_RECEIPT
assert sha256((base/NARROW/'replay.expected.txt').read_bytes()).hexdigest() == NARROW_OUTPUT

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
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
signal.setitimer(signal.ITIMER_REAL,25)

P = fmpz_mod_poly_ctx(p)
T = P.gen()
Y = 4*T-1
qplus = P([32,4,1])
qminus = P([-1,-5,1])
assert Y*Y+18*Y+12 == 16*qplus
assert Y*Y-18*Y+12 == 16*qminus
J = 2*T
D2 = 132*J**5-330*J**4+300*J**3-120*J**2+20*J-1
assert D2.degree() == 5 and D2.monic() == (T-12)*qplus*qminus
for q in (qplus,qminus):
    assert q.degree() == 2 and q.is_monic()
    assert (T.pow_mod(p,q)-T).gcd(q).degree() == 0 and T.pow_mod(p*p,q) == T
    assert q.gcd(T*T*(T-30)).degree() == 0
assert qplus.gcd(qminus).degree() == 0

def normalization(polys):
    den = 1
    for q in polys:
        for c in q.to_dict().values():
            den = lcm(den,int(c.denominator))
    co = 0
    for q in polys:
        for c in q.to_dict().values():
            co = gcd(co,int(c.numerator)*(den//int(c.denominator)))
    assert co > 0
    return den,co

def reduced_dict(q,scale):
    den,co = scale
    out = {}
    for ij,c in q.to_dict().items():
        k,rem = divmod(int(c.numerator)*(den//int(c.denominator)),co)
        assert rem == 0
        if k%p:
            out[ij] = k%p
    return out

sf = normalization([F0])
sm = normalization([q for row in M0 for q in row])
Fd = reduced_dict(F0,sf)
Md = [[reduced_dict(q,sm) for q in row] for row in M0]
del F0,M0,env

def det3(rows):
    a,b,c = rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def inspect(qt,role):
    K = fq_default_ctx(modulus=qt,var='a',fq_type='FQ_NMOD')
    R = fq_default_poly_ctx(K)
    alpha = K.gen()
    beta = alpha**p
    assert alpha != beta and beta**p == alpha
    q0,q1 = int(qt[0]),int(qt[1])
    assert alpha+beta == -K(q1) and alpha*beta == K(q0)
    pp = [(1,0)]
    for _ in range(131):
        a,b = pp[-1]
        pp.append((-q0*b%p,(a-q1*b)%p))
    fp = [K(a)+K(b)*alpha for a,b in pp]
    gp = [K(a)+K(b)*beta for a,b in pp]
    assert all(u**p == v for u,v in zip(fp,gp))

    def frob(f):
        return R([c**p for c in f.coeffs()])
    def specialize(data):
        n = max((j for _,j in data),default=-1)
        ca,cb = [K(0) for _ in range(n+1)],[K(0) for _ in range(n+1)]
        for (i,j),c in data.items():
            ca[j] = ca[j]+K(c)*fp[i]
            cb[j] = cb[j]+K(c)*gp[i]
        fa,fb = R(ca),R(cb)
        assert frob(fa) == fb
        return fa

    F = specialize(Fd)
    print('field role',role,'scale factor',tuple(int(c) for c in qt.coeffs()),
          'specialized canonical F degree',F.degree(),flush=True)
    if F.degree() < 36:
        print('EXCLUDED both scale conjugates by the pinned C and r-leader gcd; no affine assumption',flush=True)
        return 0
    assert F.degree() == 36

    M = [[specialize(u) for u in row] for row in Md]
    min3 = [det3([M[i] for i in j]) for j in combinations(range(4),3)]
    H = F
    for d in min3:
        H = H.gcd(d)
    assert 0 <= H.degree() <= 36
    H = H.monic()
    if H.degree() == 0:
        print('EMPTY joint geometric support at both scale conjugates',flush=True)
        return 0

    _,factors = H.factor()
    def coords(c):
        xs = [int(x)%p for x in c.to_list()]
        assert len(xs) <= 2
        return tuple((xs+[0,0])[:2])
    def coefficients(f):
        return tuple(coords(c) for c in f.coeffs())
    factors = sorted(factors,key=lambda q:(q[0].degree(),coefficients(q[0])))
    x = R.gen()
    z = R(0)
    check,seen = R(1),R(1)
    cnt = [0,0,0]
    minors2 = [M[i][j]*M[k][l]-M[i][l]*M[k][j]
               for i,k in combinations(range(4),2) for j,l in combinations(range(3),2)]
    for f,e in factors:
        d = f.degree()
        assert d >= 1 and e > 0 and f.is_monic() and seen.gcd(f).degree() == 0
        v = x%f
        for i in range(1,d+1):
            v = v.pow_mod(p*p,f)
            if i < d and d%i == 0:
                assert (v-x).gcd(f).degree() == 0
        assert v == x%f
        assert all(a%f == z for a in min3)
        seen,check = seen*f,check*f**e
        rank = (2 if any(q%f != z for q in minors2)
                else 1 if any(q%f != z for row in M for q in row)
                else 0)
        cnt[rank] += d
        print('OPEN irreducible r factor',coefficients(f),'multiplicity',e,
              'common M residue rank',rank,flush=True)
    assert check == H
    print('both conjugates geometric counts by rank',[(i,2*j) for i,j in enumerate(cnt)],
          'joint gcd degree',H.degree(),flush=True)
    return 2*sum(cnt)

plus = inspect(qplus,'Y^2+18Y+12')
minus = inspect(qminus,'Y^2-18Y+12')
print('remaining filled-marker scale pair: geometric open counts',plus,minus,flush=True)
if plus+minus == 0:
    print('EMPTY remaining filled-marker affine support under paid scope',flush=True)
else:
    print('OPEN rank-at-most-two residue cases only, no marker or lifting inference',flush=True)

# Independent 2x2 t=12 projection audit; no new fibre/support search.
ml = [s for s in mid.decode().splitlines() if s.startswith('factor (')]
assert len(ml) == 3
for s,d in zip(ml,(4,6,24)):
    before,after = s.split(' maximal-minor remainders ',1)
    assert ('degree '+str(d)+' common M rank 3') in before
    assert after.endswith(' REJECT factor')
    remainders = ast.literal_eval(after[:-len(' REJECT factor')])
    assert len(remainders) == 4 and all(any(c%p for c in r) for r in remainders)

def at(data,t,r):
    return sum(c*pow(t,i,p)*pow(r,j,p) for (i,j),c in data.items())%p
assert sum(c*pow(12,i,p) for (i,j),c in Fd.items() if j == 36)%p != 0
qvalues = []
for r in (12,32):
    assert at(Fd,12,r) == 0
    M = [[at(q,12,r) for q in row] for row in Md]
    qvalues.append([det3([M[i] for i in J])%p for J in ((0,1,2),(0,1,3))])
firsts = [list(row) for row in zip(*qvalues)]
contains = all(0 in row for row in firsts)
print('independent t12 projection audit: first two minors vs r=(12,32)',firsts,
      'T-12 in common resultant support',contains,flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
