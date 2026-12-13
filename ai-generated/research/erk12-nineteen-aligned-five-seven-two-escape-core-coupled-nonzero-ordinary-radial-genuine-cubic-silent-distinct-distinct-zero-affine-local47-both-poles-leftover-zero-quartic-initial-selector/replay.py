from contextlib import redirect_stdout
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import resource
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs",
    "c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector",
    "2695f87b3c64bc78f1a3bc12ea9f9a5a4c4176b5490464b5778a5e39c32c811d"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-two-quadratic-initial-selector",
    "fc1779d968283fe57ef063bed6cac959fade8e056b0877b229ff75087c553ef0"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete",
    "4dfaba62850aa11b2789da875b248d5127309074785a84e207f1eaee4c59b18a"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-augmented-square-discs",
    "ec7b9a7432586cea4bf4beb5cbbfbb72886330796372d7031e9671bd9ec82b4a"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-canonical-five-entry-valuation-ladder",
    "e11de4d35f23c1a730f48630a13c648f0d63b4ec070b1c0de130b4f386988a33"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-m-pole-leftover-zero-guarded-axis-projection",
    "114223103d51faedc8875300bbbbfeea76bc904b9f473dc6b7f51e34da0ff264"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py",
    "8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs/replay.py",
    "654680037eb3120a41adbde2ffda6779bee07c6c0e7107d9d69d5d977022f3d1"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
    "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-two-quadratic-initial-selector/receipt.txt",
    "e1ed5ce60191cc3efb7b0c90cbf01f5fb95f3e44145b09e04828e1bf3b5631c0"
  ]
]
LATE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs"
SUPPORT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt"
QUADRATIC = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-two-quadratic-initial-selector/receipt.txt"
P = 47
OUT = sys.stdout

def deadline(_s,_f):
    print('OPEN fixed quartic initial-class test: time cap',file=OUT,flush=True)
    raise SystemExit(2)

def hard(kind,maxvalue):
    _,old=resource.getrlimit(kind)
    v=maxvalue if old==resource.RLIM_INFINITY else min(old,maxvalue)
    resource.setrlimit(kind,(v,v))

class Discard:
    size=0
    def write(self,s):
        self.size+=len(s.encode('utf-8'))
        assert self.size<=64*1024
        return len(s)
    def flush(self):
        pass

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,64*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,120)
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
open_factors=[s for s in data[SUPPORT].decode().splitlines() if s.startswith('OPEN-factor ')]
assert open_factors==[
    'OPEN-factor 1 1 0901 2d01',
    'OPEN-factor 1 1 0e01 2d01',
    'OPEN-factor 1 1 2b01 0c01',
    'OPEN-factor 2 1 2d1701 2d000100',
    'OPEN-factor 4 1 0a101c0701 0000000001000000',
]
assert data[QUADRATIC].decode().splitlines()[-1]=='EMPTY entire paid quadratic r=2 residue chart'

from flint import fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
src=base/LATE/'replay.py'
raw=data[LATE+'/replay.py'].decode()
fence='\nfrom flint import fmpz_poly,fmpq_poly'
assert raw.count(fence)==1
pre=raw.split(fence,1)[0]
assert 'Ms,(den,co)=primitive([v for row in m for v in row])' in pre
assert '[F],_=primitive([rf])' in pre
env={'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [one canonical common integer F/M prefix]','exec'),env)
F,M=env['F'],env['Ms']
del env
def degrees(f):
    return (max(i for i,j in f),max(j for i,j in f))
assert degrees(F)==(126,36)
assert len(M)==12 and all(degrees(m)==(131,33) for m in M)
assert max(i for (i,j),c in F.items() if j==0 and c)==60

zeroQ=fmpq_poly([0])
TQ=fmpq_poly([0,1])
Qt=528*TQ**4-528*TQ**3+180*TQ**2-24*TQ+1
num=TQ*Qt.derivative()+2*Qt
assert num==3168*TQ**4-2640*TQ**3+720*TQ**2-72*TQ+2
assert int(num.leading_coefficient())%P==19
w=num/3168
assert w.degree()==4 and w.leading_coefficient()==1

def coeff_r(f,j):
    degree=degrees(f)[0]
    return fmpq_poly([f.get((i,j),0) for i in range(degree+1)])

def first(f):
    least=None
    coefficients={}
    centre=zeroQ
    for j in range(degrees(f)[1]+1):
        orig=coeff_r(f,j)
        if orig==zeroQ:
            continue
        if j==0:
            centre=orig%w
        v=orig
        e=0
        while True:
            q,rr=divmod(v,w)
            if rr!=zeroQ:
                break
            assert q!=zeroQ and q.degree()+4==v.degree()
            v=q
            e+=1
        assert v*w**e==orig and rr==v%w and rr.degree()<4
        if j==0:
            assert (centre==zeroQ)==(e>0)
        o=e+j
        if least is None or o<least:
            least=o
            coefficients={}
        if o==least:
            assert e not in coefficients
            coefficients[e]=rr
    assert least is not None and coefficients
    return least,coefficients,centre

nf,fc,ar=first(F)
mm=[first(m) for m in M]
nm=min(e for e,_,_ in mm)
mc=[c if e==nm else {} for e,c,_ in mm]
assert 0<=nf<=15 and 0<=nm<=65
print('exact centre F and 12 matrix entries vanish:',
      ar==zeroQ,tuple(r==zeroQ for _,_,r in mm),flush=True)
print('exact first orders F, common M, 12 entries:',nf,nm,tuple(e for e,_,_ in mm),flush=True)

signal.setitimer(signal.ITIMER_REAL,12)
S=fmpz_mod_poly_ctx(P)
T=S.gen()
h=S([10,16,28,7,1])
assert h.degree()==4 and h.is_monic() and h.is_irreducible()
assert h.gcd(h.derivative()).is_one()

def cmod(c):
    n,d=int(c.numerator),int(c.denominator)
    assert d%P!=0
    return (n%P)*pow(d%P,-1,P)%P

assert S([cmod(c) for c in w.coeffs()])==h
filled=S([-1,20,-120,300,-330,132]).compose(2*T)
leader=S([F.get((i,36),0)%P for i in range(127)])
guard=T*(T-30)*(T-37)*(T*T+7*T+38)*filled*leader
assert h.gcd(guard).is_one()
K=fq_default_ctx(modulus=h,var='a',fq_type='FQ_NMOD')
R=fq_default_poly_ctx(K)
a=K.gen()
zero,one=K(0),K(1)
assert (((a+K(7))*a+K(28))*a+K(16))*a+K(10)==zero
assert a**(P**4)==a and a**(P**2)!=a

def at(x):
    q=zero
    for b in reversed(x.coeffs()):
        q=q*a+K(cmod(b))
    return q

assert at(ar)==zero and all(at(r)==zero for _,_,r in mm)
assert at(coeff_r(F,36))!=zero
def ini(data,n):
    out=[zero for _ in range(n+1)]
    for i,c in data.items():
        assert 0<=i<=n
        out[i]=at(c)
    return out

ff=ini(fc,nf)
mf=[ini(c,nm) for c in mc]
def det3(rows):
    a0,b0,c0=rows
    return (a0[0]*(b0[1]*c0[2]-b0[2]*c0[1])-a0[1]*(b0[0]*c0[2]-b0[2]*c0[0])
            +a0[2]*(b0[0]*c0[1]-b0[1]*c0[0]))
def minors(flat):
    mat=[flat[j:j+3] for j in range(0,12,3)]
    return [det3([mat[i] for i in inds]) for inds in combinations(range(4),3)]
def field_coeff(c):
    v=[int(x)%P for x in c.to_list()]
    assert len(v)<=4
    return tuple((v+[0,0,0,0])[:4])
def pol_coeff(g):
    return tuple(field_coeff(c) for c in g.coeffs())

F0=R(ff)
M0=[R(c) for c in mf]
minor0=minors(M0)
basic=F0
for d in minor0:
    basic=basic.gcd(d)
both=basic
for i in range(0,12,3):
    both=both.gcd(M0[i])
assert (basic.is_zero() or basic.is_monic()) and (both.is_zero() or both.is_monic())
print('finite h4 class degrees F, four maximal minors:',F0.degree(),
      tuple(d.degree() for d in minor0),flush=True)
print('finite basic gcd, both-poles gcd (ascending F47^4 coefficients):',
      pol_coeff(basic),pol_coeff(both),flush=True)

minf=[c[nm] for c in mf]
pole0=minors(minf)
first0=[minf[i] for i in range(0,12,3)]
pole_basic=(ff[nf]!=zero or any(x!=zero for x in pole0))
pole_both=pole_basic or any(x!=zero for x in first0)
print('pole F and four maximal minors:',field_coeff(ff[nf]),tuple(field_coeff(x) for x in pole0),flush=True)
print('pole first column:',tuple(field_coeff(x) for x in first0),flush=True)
if basic.is_one() and pole_basic:
    print('EMPTY entire paid quartic r=0 residue chart',flush=True)
elif both.is_one() and pole_both:
    print('EMPTY both-new-poles only at the pinned quartic r=0 residue chart',flush=True)
else:
    print('OPEN both-new-poles directions: finite degree',both.degree(),'pole surviving',not pole_both,flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
