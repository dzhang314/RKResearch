from contextlib import redirect_stdout
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import resource
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete",
    "4dfaba62850aa11b2789da875b248d5127309074785a84e207f1eaee4c59b18a"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs",
    "c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree",
    "9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"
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
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector",
    "2695f87b3c64bc78f1a3bc12ea9f9a5a4c4176b5490464b5778a5e39c32c811d"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete/replay.py",
    "29e3d96ccb316244ff1f71e5232fbcafe3cda2358b0ced10c037f804ea6249cf"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs/replay.py",
    "654680037eb3120a41adbde2ffda6779bee07c6c0e7107d9d69d5d977022f3d1"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
    "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
  ]
]
INITIAL = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete"
OBS = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt"
P = 47
OUT = sys.stdout

def deadline(_s,_f):
    print('OPEN fixed quadratic initial-class test: time cap',file=OUT,flush=True)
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
assert 'OPEN-factor 2 1 2d1701 2d000100' in data[OBS].decode().splitlines()

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
src=base/INITIAL/'replay.py'
raw=data[INITIAL+'/replay.py'].decode()
fence='\nfor a in (33,38):'
assert raw.count(fence)==1
pre=raw.split(fence,1)[0]
assert 'assert nf==nm==28 and all(d==28 for d,co in ma)' in pre
env={'__file__':str(src)}
with redirect_stdout(Discard()):
    exec(compile(pre,str(src)+' [exact order-28 classes only]','exec'),env)
q,fc,mc=env['q'],env['fc'],env['mc']
assert env['nf']==env['nm']==28
assert set(fc)=={(i,28-i) for i in range(29)}
assert len(mc)==12 and all(set(b)=={(i,28-i) for i in range(2,29)} for b in mc)
del env

signal.setitimer(signal.ITIMER_REAL,12)
U=fmpz_mod_poly_ctx(P)
T=U.gen()
h=U([45,23,1])
assert h.degree()==2 and h.is_monic() and h.is_irreducible()
assert h.gcd(h.derivative()).is_one()
def cmod(a):
    n,d=int(a.numerator),int(a.denominator)
    assert d%P!=0
    return n*pow(d%P,-1,P)%P
assert U([cmod(a) for a in q.coeffs()])==h*(T-33)*(T-38)
guard=T*(T-30)*(T-37)*(T*T+7*T+38)*U([-1,20,-120,300,-330,132]).compose(2*T)
assert h.gcd(guard).is_one()
K=fq_default_ctx(modulus=h,var='a',fq_type='FQ_NMOD')
R=fq_default_poly_ctx(K)
a=K.gen()
zero,one=K(0),K(1)
assert a*a+K(23)*a+K(45)==zero
assert a**P!=a and (a**P)**P==a

def at(x):
    out=zero
    for b in reversed(x.coeffs()):
        out=out*a+K(cmod(b))
    return out

def init(cls):
    row=[zero for _ in range(29)]
    for (i,j),c in cls.items():
        assert i+j==28
        row[i]=at(c)
    return row

ff=init(fc)
mm=[init(c) for c in mc]

def det3(rows):
    a0,b0,c0=rows
    return (a0[0]*(b0[1]*c0[2]-b0[2]*c0[1])-a0[1]*(b0[0]*c0[2]-b0[2]*c0[0])
            +a0[2]*(b0[0]*c0[1]-b0[1]*c0[0]))

def minors(flat):
    m=[flat[j:j+3] for j in range(0,12,3)]
    return [det3([m[i] for i in inds]) for inds in combinations(range(4),3)]

def field_coeff(c):
    v=[int(x)%P for x in c.to_list()]
    assert len(v)<=2
    return tuple((v+[0,0])[:2])

def pol_coeff(g):
    return tuple(field_coeff(c) for c in g.coeffs())

mf=[R(a0) for a0 in mm]
gf=R(ff)
mfmin=minors(mf)
basic=gf
for d in mfmin:
    basic=basic.gcd(d)
both=basic
for i in range(0,12,3):
    both=both.gcd(mf[i])
assert (basic.is_zero() or basic.is_monic()) and (both.is_zero() or both.is_monic())
print('finite h2 class degrees F, four minors',gf.degree(),tuple(f.degree() for f in mfmin),flush=True)
print('finite basic gcd, both-poles gcd (ascending F47² coefficients)',
      pol_coeff(basic),pol_coeff(both),flush=True)

minf=[a0[28] for a0 in mm]
pmin=minors(minf)
pole_basic=(ff[28]!=zero or any(y!=zero for y in pmin))
pole_both=pole_basic or any(minf[i]!=zero for i in range(0,12,3))
print('pole F and four maximal minors',field_coeff(ff[28]),tuple(field_coeff(x) for x in pmin),flush=True)
print('pole first column',tuple(field_coeff(minf[i]) for i in range(0,12,3)),flush=True)
if basic.is_one() and pole_basic:
    print('EMPTY entire paid quadratic r=2 residue chart',flush=True)
elif both.is_one() and pole_both:
    print('EMPTY both-new-poles only at the pinned quadratic r=2 residue chart',flush=True)
else:
    print('OPEN both-new-poles directions: finite degree',both.degree(),'pole surviving',not pole_both,flush=True)
signal.setitimer(signal.ITIMER_REAL,0)
