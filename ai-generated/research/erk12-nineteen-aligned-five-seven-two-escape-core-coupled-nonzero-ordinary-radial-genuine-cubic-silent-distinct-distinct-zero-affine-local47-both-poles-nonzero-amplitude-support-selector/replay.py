from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
import resource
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target",
    "56f641cb948360249f484d930df30523ddebc29a7a0a1595acc8e059ea5e3348"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target",
    "93b365eaf6c1a15f1b5b6726b6b515e83cfdd9d05f8fea59472c1da2b5a039c0"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-all-place-filled-unit",
    "047d8680db10962edf8176218a47da4bd7f9e85252be1eed76391cf87a8e0b27"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-capsule-adjugate-support",
    "b031c8ce5b9987eceddad91023abba05974ab8274cc2de9d7e98f59f47564371"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-marker-complement-and-reverse",
    "4c524126f942b8f544fd60e096fe9005d444e8ef1b4bbf711c6c06fc2183355d"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-and-pole-double-boundaries",
    "bc62308225d9399939c7c68e21d6bd9fd3f2cd3514ba8e5c4fd37b479b338fd0"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
EXACT_REPLAY = '8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
P = 47
MAX_T = 8874
SAVED_STDOUT = sys.stdout
out_bytes = 0

def say(*args):
    global out_bytes
    line = ' '.join(map(str,args)) + '\n'
    out_bytes += len(line.encode('utf-8'))
    if out_bytes > 16*1024:
        raise SystemExit('OPEN receipt byte cap')
    print(line,end='',flush=True,file=SAVED_STDOUT)

def need(ok, reason):
    if not ok:
        say('OPEN no completed both-poles certificate:',reason)
        raise SystemExit(2)

def deadline(sig, frame):
    need(False,'time cap')

def setcap(kind, cap):
    _,hard = resource.getrlimit(kind)
    bound = cap if hard == resource.RLIM_INFINITY else min(hard,cap)
    resource.setrlimit(kind,(bound,bound))

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv) <= 2
setcap(resource.RLIMIT_AS,3*1024**3)
setcap(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)

base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
for name, expected in PINS:
    path = base/name
    raw = (path/'SHA256SUMS').read_bytes()
    assert sha256(raw).hexdigest() == expected,name
    for line in raw.decode().splitlines():
        h,rel = line.split('  ',1)
        assert sha256((path/rel).read_bytes()).hexdigest() == h,(name,rel)

from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

class Discard:
    size = 0
    def write(self,s):
        self.size += len(s.encode('utf-8'))
        need(self.size <= 64*1024,'pinned prefix stdout cap')
        return len(s)
    def flush(self):
        pass

src = base/EXACT/'replay.py'
raw = src.read_bytes()
assert sha256(raw).hexdigest() == EXACT_REPLAY
fence = '\nns=[]\nfor ii in combinations(range(4),3):'
assert raw.decode().count(fence) == 1
prefix = raw.decode().split(fence,1)[0]
assert 'assert all(z.degrees()==(131,33)' in prefix
env = {'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(prefix,str(src)+' [single exact F/M prefix]','exec'),env)
assert 'ns' not in env
F0 = env['rd'](env['g']['Fcurve']).n
M0 = env['M']
assert tuple(F0.degrees()) == (126,36)
assert len(M0) == 4 and all(len(row) == 3 for row in M0)
assert all(tuple(c.degrees()) == (131,33) for row in M0 for c in row)

def primitive_reductions(polys):
    data = [q.to_dict() for q in polys]
    den,content = 1,0
    for row in data:
        for c in row.values():
            den = lcm(den,int(c.denominator))
    for row in data:
        for c in row.values():
            content = gcd(content,int(c.numerator)*(den//int(c.denominator)))
    assert content > 0
    out = []
    for row in data:
        new = {}
        for ij,c in row.items():
            value,rem = divmod(int(c.numerator)*(den//int(c.denominator)),content)
            assert rem == 0
            if value % P:
                new[tuple(map(int,ij))] = value % P
        out.append(new)
    return out

[fd] = primitive_reductions([F0])
md = primitive_reductions([c for row in M0 for c in row])
del F0,M0,env
signal.setitimer(signal.ITIMER_REAL,60)

Bv = fmpz_mod_mpoly_ctx.get(('t','r'),P,'lex')
V = fmpz_mod_poly_ctx(P)
T = V.gen()
one, zero = V(1), V(0)
F = Bv.from_dict(fd)
need(tuple(F.degrees())[1] == 36,'canonical F lost its global r leader')
M = [[Bv.from_dict(md[3*i+j]) for j in range(3)] for i in range(4)]
a = M[0][1]
bs = [row[0] for row in M]
dcs = [c*pow(132,-1,P)%P for c in (-1,20,-120,300,-330)]
def times_Z(v):
    return [(v[j-1] if j else Bv.constant(0))-v[4]*dcs[j] for j in range(5)]
Lv = [a+dcs[1]*bs[3],*bs]
ZL = times_Z(Lv)
Z2L = times_Z(ZL)
assert M == [[Lv[i],ZL[i],Z2L[i]] for i in range(1,5)]

def hashes(ds):
    return [sha256(bytes(c for ij,z in sorted(q.items()) for c in (*ij,z))).hexdigest() for q in ds]

say('canonical mod-47 F,a,b1,b2,b3,b4 sparse digests:',*hashes([fd,md[1],md[0],md[3],md[6],md[9]]))
if a.is_zero():
    say('EMPTY nonzero-amplitude both-poles support; canonical amplitude is identically zero')
    raise SystemExit(0)

def exact_quotient(f,g):
    assert not g.is_zero()
    q = f//g
    assert q*g == f
    return q

def r_columns(d,n):
    tab = [[0]*132 for _ in range(n+1)]
    for (i,j),v in d.items():
        assert 0 <= i <= 131 and 0 <= j <= n and 0 < v < P
        tab[j][i] = v
    return [V(co) for co in tab]

fs = r_columns(fd,36)
aa = r_columns(md[1],33)
bb = [r_columns(md[3*j],33) for j in range(4)]
lead = fs[36]
assert not lead.is_zero()
marker = sum((int(c)*(2*T)**i for i,c in enumerate((-1,20,-120,300,-330,132))),zero)
assert marker.degree() == 5
guard = T*(T-30)*(T-37)*(T*T+7*T+38)*marker*lead

G = F.gcd(F.derivative('r'))
Hhor = exact_quotient(F,G)
assert Hhor.gcd(Hhor.derivative('r')).is_constant()
H = exact_quotient(Hhor,Hhor.gcd(a))
assert H.gcd(a).is_constant()
parts = []
for j,b in enumerate(bs,1):
    follow = H.gcd(b)
    piece = exact_quotient(H,follow)
    if not piece.is_constant():
        need(not b.is_zero() and piece.gcd(b).is_constant(),
             'split failed the coprime-piece guard')
        assert int(piece.degrees()[1]) > 0
        parts.append((j,piece,b))
    H = follow
need(H.is_constant() and not H.is_zero(),'all-four horizontal common factor remains')
assert len(parts) <= 4

def univar(poly):
    d = poly.to_dict()
    assert d and all(int(j) == 0 for i,j in d)
    out = [0]*(1+max(int(i) for i,j in d))
    for (i,j),c in d.items():
        out[int(i)] = int(c)%P
    return V(out)

def ubytes(poly):
    return bytes(int(c)%P for c in poly.coeffs())

proj = one
spent = 0
report = []
for j,piece,b in parts:
    m,n = tuple(map(int,piece.degrees()))
    u,v = tuple(map(int,b.degrees()))
    budget = m*v+n*u
    spent += budget
    assert spent <= MAX_T and n+v <= 69
    res = piece.resultant(b,'r') if v else b**n
    need(not res.is_zero(),'zero coprime-piece resultant')
    q = univar(res)
    assert 0 <= q.degree() <= budget
    proj *= q
    report.append((j,(m,n),(u,v),q.degree(),sha256(ubytes(q)).hexdigest()))
proj = proj.monic()
assert proj.degree() <= MAX_T
before = proj.degree()
if before:
    proj = exact_quotient(proj,proj.gcd(guard.pow_mod(before,proj)))
assert proj.is_monic() and proj.gcd(guard).is_one()
say('fixed projection pieces (index, bidegrees, degree, SHA256):',report)
say('projection cap, original degree, guard-paid degree, SHA256:',spent,before,
    proj.degree(),sha256(ubytes(proj)).hexdigest())

if proj.degree():
    factor_lc,tfac = proj.factor()
    assert int(factor_lc) == 1
else:
    tfac = []
tfac = sorted(tfac,key=lambda he:(he[0].degree(),ubytes(he[0])))
back,rad = one,one
for h,e in tfac:
    assert h.is_monic() and h.degree() > 0 and e > 0
    assert h.is_irreducible() and h.gcd(h.derivative()).is_one()
    assert rad.gcd(h).is_one() and h.gcd(guard).is_one()
    back,rad = back*h**int(e),rad*h
assert back == proj and rad.gcd(rad.derivative()).is_one()
say('certified scale factors, geometric projected scales:',len(tfac),rad.degree())

count = Counter()
geometric = 0
samples = 0
ledger = sha256()
for h,_ in tfac:
    deg = h.degree()
    if deg == 1:
        ring = V
        alpha = -int(h[0])%P
        def at(c):
            return int(c(alpha))%P
        def packed(v):
            return bytes([int(v)%P])
    else:
        field = fq_default_ctx(modulus=h,var='a',fq_type='FQ_NMOD')
        ring = fq_default_poly_ctx(field)
        def at(c):
            rr = c%h
            return field([int(v) for v in rr.coeffs()]) if not rr.is_zero() else field(0)
        def packed(v):
            row = bytes(int(w)%P for w in v.to_list())
            assert len(row) <= deg
            return row.ljust(deg,b'\x00')
        assert at(T) == field.gen()
    f,amp,forms = ring([at(c) for c in fs]),ring([at(c) for c in aa]),[
        ring([at(c) for c in j]) for j in bb]
    need(f.degree() == 36 and at(guard) != at(zero),'nonunit actual F leader or scope guard')
    joint = f.monic()
    for v in forms:
        joint = joint.gcd(v)
    assert 0 <= joint.degree() <= 36
    live = ring(1)
    if joint.degree():
        removal = joint.gcd(amp.pow_mod(36,joint))
        v = exact_quotient(joint,removal)
        live = exact_quotient(v,v.gcd(v.derivative()))
    assert live.is_monic() and live.gcd(live.derivative()).is_one()
    assert live.gcd(amp).is_one() and (f%live).is_zero()
    assert all((b%live).is_zero() for b in forms)
    degree = live.degree()
    count[(joint.degree(),degree)] += deg
    geometric += deg*degree
    hb = ubytes(h)
    rb = b''.join(packed(c) for c in live.coeffs())
    ledger.update(deg.to_bytes(2,'little')+bytes([joint.degree(),degree])+hb+rb)
    if degree and samples < 8 and len(hb)+len(rb) <= 256:
        say('OPEN example support, scale coeffs and flat r coeffs ascending:',
            tuple(hb),tuple(rb),'coefficient field width',deg)
        samples += 1

assert sum(count.values()) == rad.degree()
say('geometric t counts by (joint r degree, saturated squarefree r degree):',sorted(count.items()))
say('geometric residue pairs in target:',geometric,'complete coefficient-ledger SHA256:',ledger.hexdigest())
if geometric:
    say('OPEN nonzero-amplitude both-poles support only; no root asserted to lift')
else:
    say('EMPTY nonzero-amplitude both-poles support in the paid common affine chart')
signal.setitimer(signal.ITIMER_REAL,0)
