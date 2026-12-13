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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
    "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-w2-centre-continuation",
    "9f6c4188c476443d05ff184d4f9f861ae8ed978f3d13837f1b091a144fc88fac"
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
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
PREV = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt"
P = 47
M2 = P*P
H = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R0 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
JDET = (17,27,25,33,30,34,39,14,37,25,44,6,40)
OUT = sys.stdout

def deadline(_sig,_frame):
    print('OPEN fixed W2 centre: time cap, no result',file=OUT,flush=True)
    raise SystemExit(2)

def hard(kind,value):
    _,old = resource.getrlimit(kind)
    cap = value if old == resource.RLIM_INFINITY else min(old,value)
    resource.setrlimit(kind,(cap,cap))

class Discard:
    size = 0
    def write(self,s):
        self.size += len(s.encode('utf-8'))
        assert self.size <= 64*1024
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
base = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,digest):
    d = path.read_bytes()
    assert sha256(d).hexdigest() == digest,path
    return d

for n,h0 in PINS:
    q = base/n
    for line in checked(q/'SHA256SUMS',h0).decode().splitlines():
        h,path = line.split('  ',1)
        checked(q/path,h)
data = {n:checked(base/n,h) for n,h in FILES}
line = 'PAID transverse rank at one residue only: selected rows B3 B4 small-row depth index 3 unit determinant '+str(JDET)
assert line in data[PREV].decode().splitlines()

from flint import fmpz_mod_poly_ctx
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
F0 = env['rd'](env['g']['Fcurve']).n
mat = env['M']
assert tuple(F0.degrees()) == (126,36)
assert len(mat)==4 and all(len(row)==3 for row in mat)
assert all(tuple(c.degrees())==(131,33) for row in mat for c in row)

def primitive(polys):
    buckets = [q.to_dict() for q in polys]
    den,content = 1,0
    for coeffs in buckets:
        for c in coeffs.values():
            den = lcm(den,int(c.denominator))
    for coeffs in buckets:
        for c in coeffs.values():
            content = gcd(content,int(c.numerator)*(den//int(c.denominator)))
    assert content > 0
    out = []
    for coeffs in buckets:
        d = {}
        for ij,c in coeffs.items():
            v,rem = divmod(int(c.numerator)*(den//int(c.denominator)),content)
            assert rem == 0
            if v % M2:
                d[tuple(map(int,ij))] = v % M2
        out.append(d)
    return out

[F] = primitive([F0])
mat2 = primitive([v for row in mat for v in row])
del F0,mat,env
A = mat2[1]
B = [mat2[3*j] for j in range(4)]
signal.setitimer(signal.ITIMER_REAL,12)

U = fmpz_mod_poly_ctx(P)
V = fmpz_mod_poly_ctx(M2)
h,h2 = U(list(H)),V(list(H))
T,R,T2,R2 = U.gen(),U(list(R0)),V.gen(),V(list(R0))
assert h.degree()==13 and h.is_monic() and h.is_irreducible() and h.gcd(h.derivative()).is_one()
D = U([-1,20,-120,300,-330,132]).compose(2*T)
assert (T*(T-30)*(T-37)*(T*T+7*T+38)*D).gcd(h).is_one()

def powers(x,n,f,c):
    q = [c(1)]
    for _ in range(n):
        q.append(q[-1]*x%f)
    return q

def power_pair(t,r,h0,c0):
    return powers(t,131,h0,c0),powers(r,36,h0,c0)

p1 = power_pair(T,R,h,U)
p2 = power_pair(T2,R2,h2,V)

def evaluate(d,powpair,h0,c0):
    t,r = powpair
    v = c0(0)
    for (i,j),c in d.items():
        v += c*t[i]*r[j]
    return v%h0

def gradient(d):
    t,r = p1
    a,b = U(0),U(0)
    for (i,j),c in d.items():
        if i:
            a += (i*c)*t[i-1]*r[j]
        if j:
            b += (j*c)*t[i]*r[j-1]
    return a%h,b%h

def vector(q):
    return tuple(int(c)%P for c in q.coeffs())

def digit(q):
    a = [int(c)%M2 for c in q.coeffs()]
    assert all(c%P==0 for c in a)
    return U([c//P for c in a])%h if a else U(0)

def lift(a):
    return V(list(vector(a))) if not a.is_zero() else V(0)

assert not (sum((c*p1[0][i] for (i,j),c in F.items() if j==36),U(0))%h).is_zero()
names = ('F','A','B1','B2','B3','B4')
forms = [F,A,*B]
assert all(evaluate(q,p1,h,U).is_zero() for q in forms)
G = [gradient(q) for q in forms]
assert G[0] == (U(0),U(0))
(p_t,p_r),(q_t,q_r) = G[4],G[5]
J = (p_t*q_r-p_r*q_t)%h
assert vector(J)==JDET
J1 = J.inverse_mod(h)
assert J*J1%h == U(1)
base_digit = [digit(evaluate(q,p2,h2,V)) for q in forms]
d3,d4 = base_digit[4],base_digit[5]
dt = (p_r*d4-q_r*d3)*J1%h
dr = (q_t*d3-p_t*d4)*J1%h
assert (d3+p_t*dt+p_r*dr)%h==U(0)
assert (d4+q_t*dt+q_r*dr)%h==U(0)
cx,cy = (T2+P*lift(dt))%h2,(R2+P*lift(dr))%h2
pc = power_pair(cx,cy,h2,V)
values = [evaluate(f,pc,h2,V) for f in forms]
assert values[4].is_zero() and values[5].is_zero()
lhs = [digit(v) for v in values]
rhs = [(v+t*dt+r*dr)%h for v,(t,r) in zip(base_digit,G)]
assert lhs==rhs and lhs[0]==base_digit[0]
print('fixed degree-13 actual B3/B4 and determinant',JDET,flush=True)
print('common W2 Newton correction dt,dr',vector(dt),vector(dr),flush=True)
print('centre F,A,B1,B2,B3,B4 first digits',
      tuple((n,vector(v)) for n,v in zip(names,lhs)),flush=True)
reject = tuple(n for n,x in zip(names,lhs) if n!='A' and not x.is_zero())
if reject:
    print('EXCLUDED both-new-poles at this paid rank-zero residue; unit centre digits',reject,flush=True)
else:
    print('OPEN both-new-poles: no F or first-column centre obstruction at this digit',flush=True)
if not lhs[1].is_zero():
    print('exact auxiliary centre A is nonzero with valuation 1',flush=True)
else:
    print('centre A is divisible by 47^2; no exact A=0 claim',flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
