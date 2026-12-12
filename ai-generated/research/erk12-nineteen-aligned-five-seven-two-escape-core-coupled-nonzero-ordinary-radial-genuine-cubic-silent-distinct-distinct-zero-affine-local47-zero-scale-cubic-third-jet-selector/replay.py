PINS=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-six-smooth-zero-scale-discs","e9536698c5b93d20eead6d228c647fc9036320294da6cc4cb533576adc625370"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-census-first-quadratic-jet","17fdab38b1c6ac26803f33fd68ed47f3f1580298c9f2a4d9e32d9f3ec2f80f6a"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-gcd-h-selector","b3ec1785682b777290979fea4ed2fc798aafc79c1a3a5d673133ccab39b85329"]]
OBSERVED="70efcd0935f3f776771baa38a3abb21e424f218a368387440b8d951b2d331006"

from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations,permutations
from math import gcd,lcm
import signal
import sys

def deadline(sig,frame):
    raise SystemExit('static 145-second one-cubic selector cap')
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,145)
from flint import fmpz_poly,fmpz_mod_poly_ctx

base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
assert len(sys.argv)<=2
for name,hash_ in PINS:
    mf=(base/name/'SHA256SUMS').read_bytes()
    assert sha256(mf).hexdigest()==hash_,name
    for ent in mf.decode().splitlines():
        hx,rel=ent.split('  ',1)
        assert sha256((base/name/rel).read_bytes()).hexdigest()==hx,(name,rel)
assert sha256((base/PINS[3][0]/'replay.observed.txt').read_bytes()).hexdigest()==OBSERVED

src=base/PINS[0][0]/'replay.py'
raw=src.read_bytes()
assert sha256(raw).hexdigest()=='8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
prefix,mark,_=raw.decode().partition('\nns=[]\nfor ii in combinations(range(4),3):')
assert mark and 'assert all(z.degrees()==(131,33)' in prefix
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
    exec(compile(prefix,str(src),'exec'),z)
assert 'ns' not in z
rf=z['rd'](z['g']['Fcurve']).n
m=z['M']
assert rf.degrees()==(126,36) and len(m)==4 and all(len(row)==3 for row in m)
def primitive(Qs):
    ds=[q.to_dict() for q in Qs]
    den=lcm(*(int(c.denominator) for D in ds for c in D.values()))
    out=[{ij:int(c.numerator)*(den//int(c.denominator)) for ij,c in D.items()} for D in ds]
    co=gcd(*(c for D in out for c in D.values()))
    return [{ij:c//co for ij,c in D.items()} for D in out]
[F]=primitive([rf])
Ms=primitive([e for row in m for e in row])
def axis(f,k,n):
    return fmpz_poly([f.get((k,j),0) for j in range(n+1)])

p=47
K=fmpz_mod_poly_ctx(p)
g=K([39,31,36,1])
x=K.gen()
one,zero=K(1),K(0)
assert g.factor()[1]==[(g,1)]
h5=fmpz_poly([-8,-28,-10,11,77,38])
def mod(q):return K([int(c)%p for c in q.coeffs()])
assert mod(h5)==38*g*(x-19)*(x-36)
assert axis(F,0,36)%h5==0 and all(axis(q,0,33)%h5==0 for q in Ms)
F0=mod(axis(F,0,36))
D=F0.derivative()%g
assert D.gcd(g)==one
inv=D.inverse_mod(g)
assert D*inv%g==one
assert F0%g==zero

def seriesmul(A,B,n):
    C=[zero]*(n+1)
    for i,a in enumerate(A[:n+1]):
        if a==zero:continue
        for j,b in enumerate(B[:n+1-i]):
            if b!=zero:C[i+j]=C[i+j]+a*b
    return [u%g for u in C]
def powers(R,n):
    table=[[one]+[zero]*n]
    for _ in range(36):
        table.append(seriesmul(table[-1],R,n))
    return table
def compose(f,T,n):
    out=[zero]*(n+1)
    for (i,j),v in f.items():
        if i>n or v%p==0:continue
        for k,c in enumerate(T[j][:n+1-i]):
            if c!=zero:out[i+k]=out[i+k]+c*(v%p)
    return [u%g for u in out]
def co(q):return tuple(int(c)%p for c in q.coeffs())
R=[x]
for n in (1,2,3):
    # Evaluate the affine order-n equation at new coefficient zero to
    # obtain its known term, then solve by the true unit F_r.
    b=compose(F,powers(R,n),n)[n]
    R.append(-b*inv%g)
    assert compose(F,powers(R,n),n)==[zero]*(n+1)

T=powers(R,3)
J=[compose(q,T,3) for q in Ms]
assert all(e[:3]==[zero]*3 for e in J)
A=[list(J[i:i+3]) for i in range(0,12,3)]
A=[[e[3] for e in row] for row in A]

def det(A):
    d=zero
    for q in permutations(range(3)):
        u=K((-1)**sum(a>b for i,a in enumerate(q) for b in q[i+1:]))
        for i,j in enumerate(q):u=u*A[i][j]
        d=d+u
    return d%g
minor=[det([A[i] for i in I]) for I in combinations(range(4),3)]
print('single cubic extension: g, F_r, implicit coefficients',
      co(g),co(D),[co(a) for a in R],flush=True)
print('original M third-jet maximal minors', [co(a) for a in minor],flush=True)
print('cubic extension third jet full column rank',any(q!=zero for q in minor),flush=True)
