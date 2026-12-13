from contextlib import redirect_stdout
from hashlib import sha256
from math import gcd,lcm
from pathlib import Path
import resource
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-finite-algebra",
    "63b550fe244fc708498f3213513aaf24dba2f39b08f831e421d0f61d6931b274"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector",
    "21e01944f26a09c4beb0b713ae7f4221d7273093f4882864f772ef651f159914"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-projection-equals-degree-1681-support",
    "96d9174d9a56e5e89dd11ab46afde7cb7f4dc5d010d3f11fb0b9a5cc6da71564"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector",
    "1a447bd7e7644956b27fa56fe25ff258de44aeb69656aee23fe5d0a6af7b4ff5"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-plane-reverse-selector",
    "314e52076a17c7050dc85bd01054f93d674a3a86ac01e6514c53483fc51ef870"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
    "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/replay.py",
    "4dbc65eb42b4b76c07b95d726a488af53e7aca63f58dddf904e84de1934c430c"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/receipt.txt",
    "2f18e824859772b95c301dbfd1fc1ecf1aae70a54611966982064dcafbec8ec5"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/replay.py",
    "45fe0fd55da9d4140939ee903c694625dba6b54e43903739ceeb8faa217514ad"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
    "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-plane-reverse-selector/receipt.txt",
    "bfec9babe991452bfcc1c97af87b4127eef4a013ae4156d45f6763eea1523dc0"
  ]
]
EXACT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree"
OLD = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector"
SYN = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector"
PILOT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt"
H13OBS = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-plane-reverse-selector/receipt.txt"
P = 47
CAP = (260,112)
SPLIT_CAP = 48
PRODUCT_CAP = 500_000
GUARD_HASH = '3644a643535167d2ab413cffbed13f0cbaab07bec45034a9aa716e2caee2f416'
H13 = (9,7,22,20,44,26,12,14,41,43,40,30,1,1)
R13 = (34,30,13,11,24,39,40,27,4,34,31,34,40)
OUT = sys.stdout
size = 0

def say(*parts):
    global size
    s=' '.join(map(str,parts))+'\n'
    size+=len(s.encode('utf-8'))
    if size>32*1024:
        raise SystemExit('OPEN receipt byte cap')
    print(s,end='',file=OUT,flush=True)

def stop(why):
    say('OPEN no completed triangular preprocessing:',why)
    raise SystemExit(2)

def need(ok,why):
    if not ok:
        stop(why)

def deadline(_s,_f):
    stop('stage time cap')

def hard(kind,maxvalue):
    _,old=resource.getrlimit(kind)
    v=maxvalue if old==resource.RLIM_INFINITY else min(old,maxvalue)
    resource.setrlimit(kind,(v,v))

class Discard:
    size=0
    def write(self,s):
        self.size+=len(s.encode('utf-8'))
        need(self.size<=64*1024,'stock prefix stdout cap')
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)
base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,h):
    d=path.read_bytes()
    assert sha256(d).hexdigest()==h,path
    return d

for n,h in PINS:
    d=base/n
    for line in checked(d/'SHA256SUMS',h).decode().splitlines():
        hx,f=line.split('  ',1)
        checked(d/f,hx)
data={n:checked(base/n,h) for n,h in FILES}
past=data[OLD+'/receipt.txt'].decode().splitlines()
projection_line='projection cap, original degree, guard-paid degree, SHA256: 8874 7119 6844 '+GUARD_HASH
assert projection_line in past
assert 'certified scale factors, geometric projected scales: 72 1934' in past
assert ('geometric t counts by (joint r degree, saturated squarefree r degree): '
        '[((0, 0), 253), ((1, 0), 1654), ((2, 0), 6), ((3, 0), 12), ((5, 0), 1), ((14, 0), 4), ((32, 0), 4)]') in past
start='canonical mod-47 F,a,b1,b2,b3,b4 sparse digests: '
known=[v[len(start):].split() for v in past if v.startswith(start)]
assert len(known)==1 and len(known[0])==6
obs=data[PILOT].decode().splitlines()
site='one pinned scale/r pair '+str(H13)+' '+str(R13)+' canonical F=0, r^36 leader '
assert sum(line.startswith(site) for line in obs)==1
assert 'canonical M row-major exact residue coordinates '+str(((),)*12) in obs
h13run=data[H13OBS].decode().splitlines()
assert 'PAID three exact B3/B4 plane pivots at the fixed coordinate' in h13run
assert 'geometric unit directions finite/infinite 0 0 historically both poles 0 0' in h13run
assert h13run[-1]=='EMPTY by unit inverse-plane criterion before reverse norm at fixed coordinate'

def segment(raw,lo,hi):
    assert raw.count(lo)==raw.count(hi)==1
    tail=raw.split(lo,1)[1]
    assert hi in tail
    return lo+tail.split(hi,1)[0]

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
src=base/EXACT/'replay.py'
raw=data[EXACT+'/replay.py'].decode()
fence='\nns=[]\nfor ii in combinations(range(4),3):'
assert raw.count(fence)==1
pre=raw.split(fence,1)[0]
assert 'assert all(z.degrees()==(131,33)' in pre
env={'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [one canonical F/M prefix]','exec'),env)
assert 'ns' not in env
F0=env['rd'](env['g']['Fcurve']).n
M0=env['M']
rows=env['rows']
assert tuple(F0.degrees())==(126,36)
assert len(M0)==len(rows)==4 and all(len(r)==3 for r in M0+rows)
assert all(tuple(m.degrees())==(131,33) for row in M0 for m in row)
reads=(rows[0][1],rows[0][0],rows[1][0],rows[2][0],rows[3][0])

oldraw=data[OLD+'/replay.py'].decode()
piece=segment(oldraw,'\ndef primitive_reductions(polys):','\n[fd] = primitive_reductions([F0])')
ctx={'P':P,'gcd':gcd,'lcm':lcm}
exec(compile(piece,str(base/OLD/'replay.py')+' [normalization only]','exec'),ctx)
primitive=ctx['primitive_reductions']
[fd]=primitive([F0])
md=primitive([z for row in M0 for z in row])
ad,b1d,b2d,b3d,b4d=md[1],md[0],md[3],md[6],md[9]
dig=[sha256(bytes(c for ij,v in sorted(q.items()) for c in (*ij,v))).hexdigest()
     for q in [fd,md[1],b1d,md[3],b3d,b4d]]
need(dig==known[0],'canonical common sparse residue digests')
del env,F0,M0,rows,md,ctx,primitive
say('PAID historic six canonical polynomial digests',*dig)

signal.setitimer(signal.ITIMER_REAL,50)
C=fmpz_mod_mpoly_ctx.get(('t','r'),P,'lex')
U=fmpz_mod_poly_ctx(P)
T=U.gen()
zero,one=U(0),U(1)
F=C.from_dict(fd)
B=C.from_dict(b1d)
assert tuple(F.degrees())==(126,36) and tuple(B.degrees())==(131,33)

def quo(a,b):
    q,rem=divmod(a,b)
    assert rem.is_zero() and q*b==a
    return q

def col_r(d,k):
    assert all(0<=i<=131 and 0<=j<=k for i,j in d)
    v=[[0]*132 for _ in range(k+1)]
    for (i,j),a in d.items():
        v[j][i]=int(a)%P
    return [U(row) for row in v]

fc=col_r(fd,36)
bc=col_r(b1d,33)
b3c=col_r(b3d,33)
b4c=col_r(b4d,33)
lead=fc[36]
assert not lead.is_zero()
marker=U([-1,20,-120,300,-330,132]).compose(2*T)
assert marker.degree()==5
guard=T*(T-30)*(T-37)*(T*T+7*T+38)*marker*lead
raw=F.resultant(B,'r')
need(not raw.is_zero(),'historic B1 projection is zero')
d=raw.to_dict()
assert d and all(int(j)==0 for i,j in d)
deg=max(int(i) for i,j in d)
need(deg==7119,'historic pre-guard resultant degree')
row=[0]*(deg+1)
for (i,j),a in d.items():
    row[int(i)]=int(a)%P
p0=U(row).monic()
p0=quo(p0,p0.gcd(guard.pow_mod(deg,p0)))
def ubytes(f):
    return bytes(int(a)%P for a in f.coeffs())
need(p0.degree()==6844 and p0.is_monic() and p0.gcd(guard).is_one() and
     sha256(ubytes(p0)).hexdigest()==GUARD_HASH,'historic guarded monic resultant')
del raw,d,row,F,B

def radical(f):
    if f.degree()==0:
        return one
    n=f.degree()
    a=quo(f,f.gcd(f.derivative()))
    assert a.is_monic() and a.gcd(a.derivative()).is_one()
    tail=quo(f,f.gcd(a.pow_mod(n,f)))
    if tail.degree()==0:
        return a
    cs=tail.coeffs()
    assert tail.degree()%P==0
    assert all(int(c)==0 for i,c in enumerate(cs) if i%P)
    h=U([int(c) for c in cs[::P]])
    assert h.is_monic() and 0<h.degree()<f.degree() and h**P==tail
    b=radical(h)
    assert a.gcd(b).is_one()
    return a*b

full=radical(p0)
need(full.degree()==1934 and full.is_monic() and full.gcd(full.derivative()).is_one()
     and full.gcd(guard).is_one() and (p0%full).is_zero()
     and full.pow_mod(p0.degree(),p0).is_zero(),'historic squarefree scale support')
h=U(list(H13))
Pbase=quo(full,h)
need(Pbase.degree()==1921 and Pbase.is_monic() and Pbase.gcd(h).is_one()
     and Pbase.gcd(Pbase.derivative()).is_one() and Pbase.gcd(guard).is_one()
     and full==h*Pbase,'published h13 divide-back and unchanged guard')
say('PAID historic monic projection and exact h13 deflation',7119,6844,1934,1921,
    'guarded SHA256',GUARD_HASH,'full radical SHA256',sha256(ubytes(full)).hexdigest())
del p0,full

signal.setitimer(signal.ITIMER_REAL,65)
sr=data[SYN+'/replay.py'].decode()
lo='\ndef deg(z):'
hi='\ncoeffs = common_primitive(trip)'
piece=segment(sr,lo,hi)+hi+'\n'
script=compile(piece,str(base/SYN/'replay.py')+' [common signed triple normalization only]','exec')
a,b1,b2,b3,b4=reads
tri=[]
for label,v,vd in (('A',a,ad),('B1',b1,b1d),('B2',b2,b2d)):
    parts=[q for z in (v,b3,b4) for q in (z.a,z.b)]
    e={'parts':parts,'CAP':CAP,'stop':stop,'gcd':gcd,'lcm':lcm}
    exec(script,e)
    ds=tuple(e['deg'](q) for q in e['trip'])
    need(ds==((11,2),(11,2),(11,2)),'historic exact syzygy bidegrees '+label)
    cs=[{ij:v%P for ij,v in q.items() if v%P} for q in e['coeffs']]
    pivot,u,v=(C.from_dict(c) for c in cs)
    need(not pivot.is_zero(),'primitive pivot identically zero '+label)
    need(pivot*C.from_dict(vd)==u*C.from_dict(b3d)+v*C.from_dict(b4d),
         'signed identity on the original common residue entries '+label)
    tri.append(cs)
    del e
del reads,a,b1,b2,b3,b4,parts,script
D=C.from_dict(tri[0][0])*C.from_dict(tri[1][0])*C.from_dict(tri[2][0])
need(not D.is_zero() and all(i<=j for i,j in zip(D.degrees(),(33,6))),
     'pivot product degree or reduction')
dc=col_r({tuple(map(int,ij)):int(v)%P for ij,v in D.to_dict().items()},6)
traw=bytes(row.get((i,j),0) for block in tri for row in block for j in range(3) for i in range(12))
assert len(traw)==324

signal.setitimer(signal.ITIMER_REAL,60)
products=0

def cmul(a,b,h):
    global products
    if a.is_zero() or b.is_zero():
        return zero
    products+=1
    if products>PRODUCT_CAP:
        stop('coefficient product cap')
    return a*b%h

class Cut(Exception):
    def __init__(self,f):
        self.factor=f

def inv(a,h):
    need(not a.is_zero() and h.degree()>0,'zero or absent Euclidean leader')
    if a.degree()==0:
        b=U(pow(int(a[0]),-1,P))
    else:
        d=a.gcd(h)
        if not d.is_one():
            need(0<d.degree()<h.degree(),'invalid zero divisor for squarefree base')
            raise Cut(d)
        b=a.inverse_mod(h)
    need(cmul(a,b,h)==one,'coefficient inverse multiply-back')
    return b

def trim(a):
    while a and a[-1].is_zero():
        a.pop()
    return a

def in_block(a,h):
    return trim([u%h for u in a])

def rdiv(a,b,h):
    need(bool(b),'zero r divisor')
    if len(a)<len(b):
        return [],list(a)
    t=one if b[-1]==one else inv(b[-1],h)
    r=list(a)
    q=[zero]*(len(a)-len(b)+1)
    for j in range(len(q)-1,-1,-1):
        v=q[j]=cmul(r[j+len(b)-1],t,h)
        if not v.is_zero():
            for i,w in enumerate(b):
                r[j+i]=r[j+i]-cmul(v,w,h)
        need(r[j+len(b)-1].is_zero(),'r division did not cancel true leader')
    return trim(q),trim(r)

def rmonic(a,h):
    if not a or a[-1]==one:
        return a
    z=inv(a[-1],h)
    m=[cmul(v,z,h) for v in a]
    assert m[-1]==one
    return m

def rgcd(a,b,h):
    while b:
        _,rem=rdiv(a,b,h)
        a,b=b,rem
    return rmonic(a,h)

def rmul(a,b,h):
    if not a or not b:
        return []
    c=[zero]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]=c[i+j]+cmul(v,w,h)
    return trim(c)

def rpow(a,m,g,h):
    need(bool(g) and g[-1]==one,'unpaid r modulus')
    _,a=rdiv(a,g,h)
    z=[one]
    while m:
        if m&1:
            _,z=rdiv(rmul(z,a,h),g,h)
        m//=2
        if m:
            _,a=rdiv(rmul(a,a,h),g,h)
    return z

def one_block(h):
    f,b,c,d,p=(in_block(v,h) for v in (fc,bc,b3c,b4c,dc))
    need(len(f)==37,'guarded F r-degree on triangular block')
    f=rmonic(f,h)
    j=rgcd(f,b,h)
    need(len(j)>=2 and j[-1]==one,'historical projected F/B1 gcd missing')
    j=rgcd(rgcd(j,c,h),d,h)
    need(bool(j) and j[-1]==one,'joint r gcd not monic')
    if len(j)==1:
        return j
    w=rgcd(j,rpow(p,36,j,h),h)
    k,z=rdiv(j,w,h)
    need(not z and rmul(k,w,h)==j and k[-1]==one,'pivot saturation multiply-back')
    need(rgcd(k,p,h)==[one],'a pivot zero survives exact saturation')
    need(all(not rdiv(v,k,h)[1] for v in (f,b,c,d)), 'live block not a genuine joint divisor')
    return k

def crt_pol(a,b,f,g,gi):
    z=a+f*cmul(b-a,gi,g)
    need(z.degree()<f.degree()+g.degree() and z%f==a and z%g==b,
         'CRT coefficient multiply-back')
    return z

work=[Pbase]
covered=one
cuts=0
processed=0
blocks={}
while work:
    h=work.pop()
    try:
        j=one_block(h)
    except Cut as e:
        a=e.factor
        b=quo(h,a)
        need(a.is_monic() and b.is_monic() and 0<a.degree()<h.degree()
             and 0<b.degree()<h.degree() and a.gcd(b).is_one() and a*b==h,
             'unexpected nonunit split decomposition')
        cuts+=1
        need(cuts<=SPLIT_CAP,'zero-divisor split cap')
        work.extend([b,a])
        continue
    need(h.is_monic() and h.gcd(covered).is_one(),'terminal scale factors overlap')
    covered=covered*h
    processed+=1
    d=len(j)-1
    need(0<=d<=32 and j[-1]==one,'unexpected final r degree')
    if d==0:
        continue
    if d not in blocks:
        blocks[d]=(h,j)
        continue
    f,q=blocks[d]
    need(f.gcd(h).is_one(),'same-degree CRT factors overlap')
    gi=f.inverse_mod(h)
    need(cmul(f,gi,h)==one,'same-degree CRT inverse failed')
    n=[crt_pol(a,b,f,h,gi) for a,b in zip(q,j)]
    need(len(n)==d+1 and n[-1]==one,'merged triangular polynomial not monic')
    blocks[d]=(f*h,n)
need(covered==Pbase and processed==cuts+1,'terminal scale partition did not multiply back')

live=one
mass=0
large=0
large_t=0
table=[]
for d,(h,j) in sorted(blocks.items()):
    n=h.degree()
    need(n>0 and h.is_monic() and live.gcd(h).is_one()
         and j[-1]==one and all(v.degree()<n for v in j),'final triangular block guard')
    live=live*h
    mass+=d*n
    if d>1:
        large+=d*n
        large_t+=n
    table.append((d,n,d*n))
dead=quo(Pbase,live)
need(dead.gcd(live).is_one() and dead*live==Pbase,'discarded scale quotient guard')
need(live.degree()<=1668 and mass<=1878 and large<=237 and large_t<=27,
     'guarded old histogram dimension')
say('terminal polynomial splits',cuts,'coefficient products',products,
    'live scales',live.degree(),'discarded scales',dead.degree())
say('exact triangular (r degree, scale degree, dimension)',table,
    'total dimension',mass,'nonlinear dimension',large)
ledger=sha256()

def record(*values):
    line=' '.join(map(str,values))
    ledger.update((line+'\n').encode('ascii'))
    say(line)

record('BASE',Pbase.degree(),ubytes(Pbase).hex())
record('TRIPLES',traw.hex())
for d,(h,j) in sorted(blocks.items()):
    n=h.degree()
    rows=b''.join(ubytes(v).ljust(n,b'\x00') for v in j[:-1])
    assert len(rows)==d*n
    record('TRI',n,d,ubytes(h).hex(),rows.hex())
say('READY guarded triangular preprocessing only',ledger.hexdigest())
signal.setitimer(signal.ITIMER_REAL,0)
