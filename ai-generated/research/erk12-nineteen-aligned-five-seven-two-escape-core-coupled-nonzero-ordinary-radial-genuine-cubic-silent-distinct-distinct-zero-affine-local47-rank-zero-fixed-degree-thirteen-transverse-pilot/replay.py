from contextlib import redirect_stdout
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import ast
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-projection-equals-degree-1681-support",
    "96d9174d9a56e5e89dd11ab46afde7cb7f4dc5d010d3f11fb0b9a5cc6da71564"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-simple-fibre-transverse-ingress",
    "5650ba7385171c40f39f5331d524ffb91989026a39378e7ae0ba8a750917683b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-degree-thirteen-canonical-f-selector",
    "f4957cda492bd5a0ac2818807fc4b8b6577eeaa30ccbb52c558ec4b924b814e9"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-old-marker-compensation-selector",
    "dd0b1b89ae8d0c31b49d2bd97c9bc5d0bd947dfc731c59456f4a0abd54afb0fe"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-degree-thirteen-canonical-f-selector/OBSERVED.txt",
    "e8f5dbf7188abae7797d4db06bfb635a128809b5e7e106d934f39e72f5967ec8"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-degree-thirteen-canonical-f-selector/RECEIPT.sha256",
    "befd2c95cb0cb7bd863e428bb9e42e29c05e2183d591a823975f801cdf1aeb74"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-old-marker-compensation-selector/OBSERVED.txt",
    "e82e431e397d132aa8c50f1cda29f0a6463e427ee7bbd7843a4790a8c5152bf3"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-old-marker-compensation-selector/RECEIPT.sha256",
    "4e6aa1865e3e60f6ab8b9e4131b20d4b2029751668f935b978febe1af503a8e4"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
F_OBS = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-shallow-filled-degree-thirteen-canonical-f-selector/OBSERVED.txt"
P = 47
H = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R0 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
OUT = sys.stdout

def stop(message):
    print('OPEN fixed ingress only:',message,file=OUT,flush=True)
    raise SystemExit(2)

def deadline(sig, frame):
    stop('time cap')

def hard(kind, value):
    _,old = resource.getrlimit(kind)
    v = value if old == resource.RLIM_INFINITY else min(old,value)
    resource.setrlimit(kind,(v,v))

class Discard:
    size = 0
    def write(self,s):
        self.size += len(s.encode('utf-8'))
        if self.size > 64*1024:
            stop('canonical prefix output cap')
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv) <= 2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent

def checked(path,h):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == h,path
    return data

for name,h in PINS:
    packet = base/name
    for line in checked(packet/'SHA256SUMS',h).decode().splitlines():
        digest,rel = line.split('  ',1)
        checked(packet/rel,digest)
data = {name:checked(base/name,h) for name,h in FILES}
tag = ' actual residue r '
lines = [line for line in data[F_OBS].decode().splitlines()
         if line.startswith('one irreducible degree-13 scale field; derived v ') and tag in line]
assert len(lines) == 1 and tuple(ast.literal_eval(lines[0].split(tag,1)[1])) == R0

from flint import fmpz_mod_poly_ctx
U = fmpz_mod_poly_ctx(P)
T = U.gen()
h,r = U(list(H)),U(list(R0))
assert h.is_monic() and h.degree() == 13 and h.is_irreducible()
assert h.gcd(h.derivative()).is_one() and r.degree() < 13
assert not r.is_zero() and r != U(2)
D5 = U([-1,20,-120,300,-330,132])
filled = D5.compose(2*T)
assert (T*(T-30)*(T-37)*(T*T+7*T+38)*filled).gcd(h).is_one()

src = base/EXACT/'replay.py'
raw = data[EXACT+'/replay.py'].decode()
fence = '\nns=[]\nfor ii in combinations(range(4),3):'
assert raw.count(fence) == 1
prefix = raw.split(fence,1)[0]
assert 'assert all(z.degrees()==(131,33)' in prefix
env = {'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(prefix,str(src)+' [single canonical F/M prefix]','exec'),env)
assert 'ns' not in env
exact_f = env['rd'](env['g']['Fcurve']).n
exact_m = env['M']
assert tuple(exact_f.degrees()) == (126,36)
assert len(exact_m) == 4 and all(len(row) == 3 for row in exact_m)
assert all(tuple(v.degrees()) == (131,33) for row in exact_m for v in row)

def primitive_data(polys):
    data = [q.to_dict() for q in polys]
    den,content = 1,0
    for row in data:
        for c in row.values():
            den = lcm(den,int(c.denominator))
    for row in data:
        for c in row.values():
            content = gcd(content,int(c.numerator)*(den//int(c.denominator)))
    assert content > 0
    ds = []
    for row in data:
        red = {}
        for ij,c in row.items():
            val,rem = divmod(int(c.numerator)*(den//int(c.denominator)),content)
            assert rem == 0
            if val % P:
                red[tuple(map(int,ij))] = val % P
        ds.append(red)
    return ds

[fd] = primitive_data([exact_f])
m = primitive_data([v for row in exact_m for v in row])
del env,exact_f,exact_m
signal.setitimer(signal.ITIMER_REAL,20)

def powers(q,n):
    xs = [U(1)]
    for _ in range(n):
        xs.append(xs[-1]*q%h)
    return xs

tp,rp = powers(T,131),powers(r,36)
z = U(0)

def et(q, gradients=False):
    v,vt,vr = U(0), U(0), U(0)
    for (i,j),c in q.items():
        v += c*tp[i]*rp[j]
        if gradients:
            if i:
                vt += (i*c)*tp[i-1]*rp[j]
            if j:
                vr += (j*c)*tp[i]*rp[j-1]
    return v%h,vt%h,vr%h

def cc(q):
    return tuple(int(c)%P for c in q.coeffs())

f,ft,fr = et(fd,True)
assert f == z, 'independent canonical F specialization differs from pinned zero'
leader = sum((v*tp[i] for (i,j),v in fd.items() if j == 36),z)%h
if leader == z:
    stop('unit evaluated r^36 leader not paid')
print('one pinned scale/r pair',H,R0,'canonical F=0, r^36 leader',cc(leader),flush=True)
a,at,ar = et(m[1],True)
b = [et(m[3*j],True) for j in range(4)]
mt = [et(d)[0] for d in m]
dcs = [c*pow(132,-1,P)%P for c in (-1,20,-120,300,-330)]
L = [(a+dcs[1]*b[3][0])%h,*[v[0] for v in b]]
def timesZ(ls):
    return [((ls[j-1] if j else z)-ls[4]*dcs[j])%h for j in range(5)]
L1 = timesZ(L)
L2 = timesZ(L1)
assert mt == [v for j in range(1,5) for v in (L[j],L1[j],L2[j])]
print('canonical M row-major exact residue coordinates',tuple(cc(v) for v in mt),flush=True)
if any(v != z for v in mt):
    stop('nonzero canonical M; outside rank-zero Jacobian pilot')

names = ('F','B1','B2','B3','B4')
gr = [(ft,fr),*[(u,v) for _,u,v in b]]
print('gradients in (t,r) order',tuple((n,cc(u),cc(v)) for n,(u,v) in zip(names,gr)),
      'and A',cc(at),cc(ar),flush=True)
unit_r = tuple(n for n,(_,v) in zip(names,gr) if v!=z)
print('unit r-derivative rows',unit_r,flush=True)
rows = []
for i,j in combinations(range(5),2):
    x,y = gr[i]
    w,v = gr[j]
    det = (x*v-y*w)%h
    if det != z:
        d = j if i == 0 else i
        rows.append((d,i,j,det))
print('unit transverse determinants',tuple((names[i],names[j],cc(det))
                                           for _,i,j,det in rows),flush=True)
if not rows:
    stop('no unit two-row gradient at this pinned coordinate')
d,i,j,det = min(rows,key=lambda x:(-x[0],x[1],x[2]))
print('PAID transverse rank at one residue only: selected rows',names[i],names[j],
      'small-row depth index',d,'unit determinant',cc(det),flush=True)
print('OPEN no exact center A test performed; no exclusion',flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
