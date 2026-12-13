from contextlib import redirect_stdout
from hashlib import sha256
from math import gcd,lcm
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
    "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-projection-equals-degree-1681-support",
    "96d9174d9a56e5e89dd11ab46afde7cb7f4dc5d010d3f11fb0b9a5cc6da71564"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-canonical-five-entry-valuation-ladder",
    "e11de4d35f23c1a730f48630a13c648f0d63b4ec070b1c0de130b4f386988a33"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-simple-fibre-transverse-ingress",
    "5650ba7385171c40f39f5331d524ffb91989026a39378e7ae0ba8a750917683b"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
    "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-w2-selector/receipt.txt",
    "bc26bdcf3a49f8842d247e2e6998d4d0f36fa2abff89fe8564eb912d5d78c521"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
OBSERVED = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt"
P = 47
H = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R0 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
JDET = (17,27,25,33,30,34,39,14,37,25,44,6,40)
CAP = (260,112)
OUT = sys.stdout

def stop(why):
    print('OPEN no syzygy exclusion:',why,file=OUT,flush=True)
    raise SystemExit(2)

def timeout(_s,_f):
    stop('time cap')

def hard(kind,value):
    _,old = resource.getrlimit(kind)
    cap = value if old == resource.RLIM_INFINITY else min(old,value)
    resource.setrlimit(kind,(cap,cap))

class Discard:
    size = 0
    def write(self,s):
        self.size += len(s.encode('utf-8'))
        if self.size>64*1024:
            stop('pinned prefix output cap')
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,timeout)
signal.setitimer(signal.ITIMER_REAL,145)
base = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest()==digest,path
    return raw

for n,h0 in PINS:
    packet = base/n
    for line in checked(packet/'SHA256SUMS',h0).decode().splitlines():
        h,d = line.split('  ',1)
        checked(packet/d,h)
data = {n:checked(base/n,h) for n,h in FILES}
obs = data[OBSERVED].decode().splitlines()
line = 'PAID transverse rank at one residue only: selected rows B3 B4 small-row depth index 3 unit determinant '+str(JDET)
assert line in obs
prefix_obs = 'one pinned scale/r pair '+str(H)+' '+str(R0)+' canonical F=0, r^36 leader '
assert sum(v.startswith(prefix_obs) for v in obs)==1

from flint import fmpz_mod_poly_ctx
src = base/EXACT/'replay.py'
raw = data[EXACT+'/replay.py'].decode()
fence = '\n# Homogenize the affine tenth recovery once at matrix level, then use'
assert raw.count(fence)==1
pre = raw.split(fence,1)[0]
assert pre.rstrip().endswith('rows=[[q.get((j,),K.zero)for q in cs]for j in (1,2,3,4)]')
env = {'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [three coefficient pairs only]','exec'),env)
assert 'ns' not in env and 'M' not in env
rows = env['rows']
assert len(rows)==4 and all(len(row)==3 for row in rows)
xyz = [rows[0][1], rows[2][0], rows[3][0]]
parts = [v for z in xyz for v in (z.a,z.b)]
del env,rows,xyz
signal.setitimer(signal.ITIMER_REAL,25)

def deg(z):
    return tuple(map(int,z.degrees())) if z!=0 else (-1,-1)

def fits(z,bound):
    return all(a<=b for a,b in zip(deg(z),bound))

def mulfit(a,b,bound):
    if a==0 or b==0:
        return a*b
    if not all(i+j<=k for i,j,k in zip(deg(a),deg(b),bound)):
        stop('fixed symbolic degree cap')
    return a*b

def exact_quot(a,b):
    assert b!=0
    q = a//b
    assert q*b==a
    return q

assert len(parts)==6 and all(u.d!=0 for u in parts)
if not all(fits(q,CAP) for v in parts for q in (v.n,v.d)):
    stop('stock coefficient degree cap')
d = parts[0].d
for v in parts[1:]:
    gd = d.gcd(v.d)
    d = mulfit(exact_quot(d,gd),v.d,CAP)
coeff = [mulfit(v.n,exact_quot(d,v.d),CAP) for v in parts]
pa,qa,p3,q3,p4,q4 = coeff
trip = [p3*q4-p4*q3,pa*q4-p4*qa,p3*qa-pa*q3]
assert all(fits(v,(2*CAP[0],2*CAP[1])) for v in trip)
if all(v==0 for v in trip):
    stop('all three rational coefficient minors are identically zero')
g = next(v for v in trip if v!=0)
for v in trip:
    if v!=0:
        g = g.gcd(v)
trip = [exact_quot(v,g) for v in trip]
DD,U,V = trip
assert DD*pa==U*p3+V*p4
assert DD*qa==U*q3+V*q4

def numden(c):
    if hasattr(c,'numerator') and hasattr(c,'denominator'):
        return int(c.numerator),int(c.denominator)
    return int(c),1

def common_primitive(polys):
    dictionaries = [q.to_dict() for q in polys]
    denom,content = 1,0
    for dd in dictionaries:
        for c in dd.values():
            denom = lcm(denom,numden(c)[1])
    clear = []
    for dd in dictionaries:
        row = {}
        for ij,c in dd.items():
            n,e = numden(c)
            assert denom%e==0
            v = n*(denom//e)
            if v:
                row[tuple(map(int,ij))] = v
                content = gcd(content,v)
        clear.append(row)
    assert content>0
    out = []
    verified = 0
    for dd in clear:
        row = {}
        for ij,c in dd.items():
            v,rem = divmod(c,content)
            assert rem==0 and v*content==c
            row[ij] = v
            verified = gcd(verified,v)
        out.append(row)
    assert verified==1
    return out

coeffs = common_primitive(trip)
C = fmpz_mod_poly_ctx(P)
T = C.gen()
h,r = C(list(H)),C(list(R0))
assert h.is_monic() and h.degree()==13 and h.is_irreducible() and h.gcd(h.derivative()).is_one()
guard = T*(T-30)*(T-37)*(T*T+7*T+38)*C([-1,20,-120,300,-330,132]).compose(2*T)
assert guard.gcd(h).is_one()

def powers(a,n):
    vals = [C(1)]
    for _ in range(n):
        vals.append(vals[-1]*a%h)
    return vals

t0,r0 = powers(T,2*CAP[0]),powers(r,2*CAP[1])
def evaluate(d):
    ans = C(0)
    for (i,j),v in d.items():
        if v%P:
            ans += (v%P)*t0[i]*r0[j]
    return ans%h

values = [evaluate(q) for q in coeffs]
print('one original three-row syzygy: denominator, common minor factor, final triple bidegrees',
      deg(d),deg(g),tuple(deg(q) for q in trip),flush=True)
print('common primitive Delta,U,V residues:',
      tuple(tuple(int(c)%P for c in v.coeffs()) for v in values),flush=True)
if values[0].is_zero():
    assert values[1].is_zero() and values[2].is_zero(), 'violates transverse derivative implication'
    print('OPEN nonunit Delta: coefficient-base locus persists, no division',flush=True)
else:
    print('EXCLUDED both-new-poles at the fixed degree-13 rank-zero factor; unit Delta',flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
