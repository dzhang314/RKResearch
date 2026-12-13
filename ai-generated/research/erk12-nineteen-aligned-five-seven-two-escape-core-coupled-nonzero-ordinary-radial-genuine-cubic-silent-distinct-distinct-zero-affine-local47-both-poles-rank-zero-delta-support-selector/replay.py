from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from math import gcd,lcm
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector",
    "1a447bd7e7644956b27fa56fe25ff258de44aeb69656aee23fe5d0a6af7b4ff5"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector",
    "21e01944f26a09c4beb0b713ae7f4221d7273093f4882864f772ef651f159914"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-projection-equals-degree-1681-support",
    "96d9174d9a56e5e89dd11ab46afde7cb7f4dc5d010d3f11fb0b9a5cc6da71564"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/replay.py",
    "45fe0fd55da9d4140939ee903c694625dba6b54e43903739ceeb8faa217514ad"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/receipt.txt",
    "fd2360dafd4b94745e8cc687891062bc597632f9f87b117edf134a2321f79ec2"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/replay.py",
    "4dbc65eb42b4b76c07b95d726a488af53e7aca63f58dddf904e84de1934c430c"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/receipt.txt",
    "2f18e824859772b95c301dbfd1fc1ecf1aae70a54611966982064dcafbec8ec5"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
SYN = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector"
POLE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector"
P = 47
MAX_T = 648
H13 = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R13 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
OUT = sys.stdout
logged = 0

def say(*args):
    global logged
    line = ' '.join(map(str,args))+'\n'
    logged += len(line.encode('utf-8'))
    if logged > 112*1024:
        raise SystemExit('OPEN receipt byte cap')
    print(line,end='',file=OUT,flush=True)

def stop(why):
    say('OPEN no completed guarded Delta-support certificate:',why)
    raise SystemExit(2)

def need(ok,why):
    if not ok:
        stop(why)

def timeout(_sig,_frame):
    stop('time cap')

def hard(kind,val):
    _,old = resource.getrlimit(kind)
    cap = val if old == resource.RLIM_INFINITY else min(val,old)
    resource.setrlimit(kind,(cap,cap))

class Discard:
    size = 0
    def write(self,s):
        self.size += len(s.encode('utf-8'))
        need(self.size <= 64*1024,'canonical prefix output cap')
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,128*1024)
signal.signal(signal.SIGALRM,timeout)
signal.setitimer(signal.ITIMER_REAL,145)
base = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest()==digest,path
    return raw

for n,d in PINS:
    packet = base/n
    for line in checked(packet/'SHA256SUMS',d).decode().splitlines():
        h,path = line.split('  ',1)
        checked(packet/path,h)
data = {n:checked(base/n,h) for n,h in FILES}

def unique_cut(raw,lo,hi):
    assert raw.count(lo)==raw.count(hi)==1
    a,tail = raw.split(lo,1)
    assert hi in tail
    return lo+tail.split(hi,1)[0]

from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
src = base/EXACT/'replay.py'
raw = data[EXACT+'/replay.py'].decode()
fence = '\nns=[]\nfor ii in combinations(range(4),3):'
assert raw.count(fence)==1
pre = raw.split(fence,1)[0]
assert 'assert all(z.degrees()==(131,33)' in pre
env = {'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [single F/M and head-coefficient prefix]','exec'),env)
assert 'ns' not in env
F0 = env['rd'](env['g']['Fcurve']).n
M0 = env['M']
rows = env['rows']
assert tuple(F0.degrees())==(126,36)
assert len(M0)==4 and all(len(row)==3 for row in M0)
assert all(tuple(q.degrees())==(131,33) for row in M0 for q in row)
assert len(rows)==4 and all(len(row)==3 for row in rows)
parts = [v for z in (rows[0][1],rows[2][0],rows[3][0]) for v in (z.a,z.b)]

# Use precisely the normalization from the observed nonzero-amplitude pole provider.
raw_pole = data[POLE+'/replay.py'].decode()
segment = unique_cut(raw_pole,'\ndef primitive_reductions(polys):','\n[fd] = primitive_reductions([F0])')
p_env = {'P':P,'gcd':gcd,'lcm':lcm}
exec(compile(segment,str(base/POLE/'replay.py')+' [normalization only]','exec'),p_env)
primitive = p_env['primitive_reductions']
[fd] = primitive([F0])
md = primitive([q for row in M0 for q in row])
del F0,M0,rows,env

# Reuse exactly the common polynomial/scalar normalization of all three syzygy minors.
signal.setitimer(signal.ITIMER_REAL,25)
rs = data[SYN+'/replay.py'].decode()
segment = unique_cut(rs,'\ndef deg(z):','\ncoeffs = common_primitive(trip)')
s_env = {'parts':parts,'CAP':(260,112),'stop':stop,'gcd':gcd,'lcm':lcm}
exec(compile(segment+'\ncoeffs = common_primitive(trip)\n',
             str(base/SYN/'replay.py')+' [three-minor normalization only]','exec'),s_env)
dx = s_env['coeffs']
assert len(dx)==3 and all(tuple(q.degrees())==(11,2) for q in s_env['trip'])
del parts,s_env

signal.setitimer(signal.ITIMER_REAL,30)
C = fmpz_mod_mpoly_ctx.get(('t','r'),P,'lex')
S = fmpz_mod_poly_ctx(P)
T = S.gen()
zero,one = S(0),S(1)
F = C.from_dict(fd)
D = C.from_dict({ij:v%P for ij,v in dx[0].items() if v%P})
need(not D.is_zero(),'primitive Delta reduction unexpectedly zero')
need(int(F.degrees()[1])==36,'canonical F global r leader')
assert all(int(d)<=b for d,b in zip(D.degrees(),(11,2)))
M = [[C.from_dict(md[3*i+j]) for j in range(3)] for i in range(4)]
a,b = M[0][1],[row[0] for row in M]
dcs = [v*pow(132,-1,P)%P for v in (-1,20,-120,300,-330)]
def times_z(v):
    return [(v[j-1] if j else C.constant(0))-v[4]*dcs[j] for j in range(5)]
L = [a+dcs[1]*b[3],*b]
L1 = times_z(L)
L2 = times_z(L1)
assert M == [[L[i],L1[i],L2[i]] for i in range(1,5)]

def pows(x,n,h):
    p = [S(1)]
    for _ in range(n):
        p.append(p[-1]*x%h)
    return p

h13,rr = S(list(H13)),S(list(R13))
assert h13.degree()==13 and h13.is_monic() and h13.is_irreducible()
tx,rx = pows(T,11,h13),pows(rr,2,h13)
def old_residue(poly):
    out = S(0)
    for (i,j),v in poly.items():
        out += int(v)%P*tx[i]*rx[j]
    return tuple(int(v)%P for v in (out%h13).coeffs())

header = 'common primitive Delta,U,V residues: '
lines = [row[len(header):] for row in data[SYN+'/receipt.txt'].decode().splitlines() if row.startswith(header)]
assert len(lines)==1
prior = ast.literal_eval(lines[0])
assert tuple(old_residue(q) for q in dx)==prior and prior[0]

def columns(d,rt,tt):
    arr = [[0]*(tt+1) for j in range(rt+1)]
    for (i,j),v in d.items():
        assert i<=tt and j<=rt
        arr[j][i]=v%P
    return [S(c) for c in arr]

fs = columns(fd,36,126)
ds = columns(dx[0],2,11)
aas = columns(md[1],33,131)
bs = [columns(md[3*j],33,131) for j in range(4)]
leader = fs[36]
assert not leader.is_zero()
marker = S([-1,20,-120,300,-330,132]).compose(2*T)
assert marker.degree()==5
guard = T*(T-30)*(T-37)*(T*T+7*T+38)*marker*leader

def quo(f,g):
    assert not g.is_zero()
    q = f//g
    assert q*g==f
    return q

Fh = quo(F,F.gcd(F.derivative('r')))
assert Fh.gcd(Fh.derivative('r')).is_constant()
G = Fh.gcd(D)
Freg,Dreg = quo(Fh,G),quo(D,G)
assert Freg.gcd(Dreg).is_constant()
pieces = [] if Freg.is_constant() else [('regular',Freg,Dreg)]
Hnow = G
for tag,f in zip(('A','B1','B2','B3','B4'),(a,*b)):
    next_h = Hnow.gcd(f)
    R = quo(Hnow,next_h)
    if not R.is_constant():
        assert not f.is_zero() and R.gcd(f).is_constant()
        pieces.append((tag,R,f))
    Hnow = next_h
need(Hnow.is_constant() and not Hnow.is_zero(),'all-five horizontal factor remains')

def univar(f):
    u = f.to_dict()
    assert u and all(int(j)==0 for i,j in u)
    row = [0]*(1+max(int(i) for i,j in u))
    for (i,j),v in u.items():
        row[int(i)] = int(v)%P
    return S(row)

def ubytes(f):
    return bytes(int(v)%P for v in f.coeffs())

proj,spent,record = one,0,[]
assert len(pieces)<=6
for tag,A0,B0 in pieces:
    x,y = tuple(map(int,A0.degrees()))
    u,v = tuple(map(int,B0.degrees()))
    assert y>0 and y+v<=38
    bound = x*v+y*u
    spent += bound
    assert spent<=MAX_T
    res = A0.resultant(B0,'r') if v else B0**y
    need(not res.is_zero(),'claimed coprime-piece resultant is zero')
    R = univar(res)
    assert 0<=R.degree()<=bound
    proj *= R
    record.append((tag,(x,y),(u,v),R.degree(),sha256(ubytes(R)).hexdigest()))
proj = proj.monic()
before = proj.degree()
assert 0<=before<=spent<=MAX_T
if before:
    proj = quo(proj,proj.gcd(guard.pow_mod(before,proj)))
assert proj.is_monic() and proj.gcd(guard).is_one()
say('previous fixed unit Delta residues matched; exact triple bidegrees (11,2)')
say('horizontal F, shared G, modular Delta bidegrees:',Fh.degrees(),G.degrees(),D.degrees())
say('fixed pieces (tag, bidegrees, projection degree, SHA256):',record)
say('degree cap used, initial and guard-saturated projection degrees:',spent,before,proj.degree(),
    'SHA256',sha256(ubytes(proj)).hexdigest())

if proj.degree():
    lc,fac = proj.factor()
    assert int(lc)==1
else:
    fac = []
fac = sorted(fac,key=lambda q:(q[0].degree(),ubytes(q[0])))
back,rad = one,one
for h,k in fac:
    assert k>0 and h.degree()>0 and h.is_monic()
    assert h.is_irreducible() and h.gcd(h.derivative()).is_one() and rad.gcd(h).is_one()
    back,rad = back*h**int(k),rad*h
assert back==proj and rad.gcd(guard).is_one()
say('verified projection factors and geometric scales:',len(fac),rad.degree())

hist = Counter()
geo_t,geo_pair = 0,0
digest = sha256()
for h,_ in fac:
    n = h.degree()
    if n==1:
        R = S
        alpha = -int(h[0])%P
        def at(q):
            return int(q(alpha))%P
        def packed(c):
            return bytes([int(c)%P])
    else:
        K = fq_default_ctx(modulus=h,var='a',fq_type='FQ_NMOD')
        R = fq_default_poly_ctx(K)
        def at(q):
            a0 = q%h
            return K([int(c) for c in a0.coeffs()]) if not a0.is_zero() else K(0)
        def packed(c):
            co = bytes(int(x)%P for x in c.to_list())
            assert len(co)<=n
            return co.ljust(n,b'\x00')
        assert at(T)==K.gen()
    def sp(xs):
        return R([at(v) for v in xs])
    f,d,a0 = sp(fs),sp(ds),sp(aas)
    ff = [d,a0,*[sp(v) for v in bs]]
    need(f.degree()==36 and at(guard)!=at(zero),'evaluated leader or scope guard')
    j = f.monic()
    for v in ff:
        j = j.gcd(v)
    assert 0<=j.degree()<=36
    jr = quo(j,j.gcd(j.derivative()))
    assert jr.is_monic() and jr.gcd(jr.derivative()).is_one()
    assert (f%jr).is_zero() and all((v%jr).is_zero() for v in ff)
    hist[(d.degree(),j.degree(),jr.degree())] += n
    hb = ubytes(h)
    q = b''.join(packed(v) for v in jr.coeffs())
    digest.update(n.to_bytes(2,'little')+bytes([j.degree(),jr.degree()])+hb+q)
    if jr.degree()>0:
        geo_t += n
        geo_pair += n*jr.degree()
        say('OPEN-factor',n,jr.degree(),hb.hex(),q.hex())
assert sum(hist.values())==rad.degree()
say('geometric t counts by (specialized Delta degree, joint gcd degree, squarefree joint degree):',
    sorted(hist.items()))
say('complete specialization ledger SHA256:',digest.hexdigest())
say('rank-zero Delta geometric scales and pairs:',geo_t,geo_pair)
if geo_pair:
    say('OPEN geometric support only; no residue asserted to lift')
else:
    say('EMPTY guarded F=M=Delta=0; both new poles excluded in the shared paid chart')
signal.setitimer(signal.ITIMER_REAL,0)
