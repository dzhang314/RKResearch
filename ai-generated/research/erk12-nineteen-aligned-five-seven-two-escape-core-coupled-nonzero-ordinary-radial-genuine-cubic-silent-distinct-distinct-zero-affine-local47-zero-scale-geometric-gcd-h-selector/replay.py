PINS=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets","a5849f791c07d8cf524b0c1e28df993056be9b30d71fabfb88ec90e438517625"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-six-smooth-zero-scale-discs","e9536698c5b93d20eead6d228c647fc9036320294da6cc4cb533576adc625370"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-complete","fe09816119c26946a192d23525004551344e4bbf272b4f3c579482813770f363"]]

from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations,permutations
from math import gcd,lcm
import signal
import sys

def deadline(sig, frame):
    raise SystemExit('static 145-second exact-prefix selector cap')
signal.signal(signal.SIGALRM, deadline)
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
src=base/PINS[0][0]/'replay.py'
raw=src.read_bytes()
assert sha256(raw).hexdigest()=='8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
prefix,guard,tail=raw.decode().partition('\nns=[]\nfor ii in combinations(range(4),3):')
assert guard and 'fmpq_mpoly_ctx' in prefix and 'assert all(z.degrees()==(131,33)' in prefix
assert 'exact Q Newton contacts' not in prefix
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
    exec(compile(prefix,str(src),'exec'),z)
assert 'ns' not in z, 'no generic minors or resultants may be constructed'
m=z['M']
rf=z['rd'](z['g']['Fcurve']).n
assert rf.degrees()==(126,36) and len(m)==4 and all(len(row)==3 for row in m)

# Use exactly the prior common primitive integer normalization.
def primitive(Qs):
    ds=[q.to_dict() for q in Qs]
    den=lcm(*(int(c.denominator) for D in ds for c in D.values()))
    out=[{ij:int(c.numerator)*(den//int(c.denominator)) for ij,c in D.items()} for D in ds]
    co=gcd(*(c for D in out for c in D.values()))
    assert co>0
    return [{ij:c//co for ij,c in D.items()} for D in out]
[F]=primitive([rf])
ms=primitive([q for row in m for q in row])

def mat(a):
    assert len(a)==12
    return [a[i:i+3] for i in range(0,12,3)]

def axis(poly,k,n):
    return fmpz_poly([poly.get((k,i),0) for i in range(n+1)])

F0,Ft=axis(F,0,36),axis(F,1,36)
M0,Mt=mat([axis(q,0,33) for q in ms]),mat([axis(q,1,33) for q in ms])
h=fmpz_poly([4,4,7])
assert F0%h==0 and all(e%h==0 for row in M0 for e in row)
G=F0
for row in M0:
    for e in row:G=G.gcd(e)
assert G%h==0

p=47
K=fmpz_mod_poly_ctx(p)
def mod(q):
    return K([int(c)%p for c in q.coeffs()])
def co(q):
    return tuple(int(c)%p for c in q.coeffs())
def monic(q):
    assert q!=K(0)
    return q*pow(int(q[q.degree()]),-1,p)

Fbar,Et=mod(F0),mod(Ft)
assert Fbar!=K(0)
Mbar=mat([mod(q) for row in M0 for q in row])
Mbar1=mat([mod(q) for row in Mt for q in row])

def det(A):
    n=len(A)
    r=K(0)
    for js in permutations(range(n)):
        d=K((-1)**sum(a>b for i,a in enumerate(js) for b in js[i+1:]))
        for i,j in enumerate(js):d=d*A[i][j]
        r=r+d
    return r
def minors(A,k):
    return [det([[A[i][j] for j in J] for i in I])
            for I in combinations(range(4),k) for J in combinations(range(3),k)]
def gfactors(P):
    return sorted(P.factor()[1],key=lambda q:(q[0].degree(),co(q[0])))

actual=Fbar
for g in minors(Mbar,3):actual=actual.gcd(g)
actual=monic(actual)
rank_zero=Fbar
for row in Mbar:
    for e in row:rank_zero=rank_zero.gcd(e)
rank_zero=monic(rank_zero)
exactbar=mod(G)
assert exactbar!=K(0)
factors=gfactors(actual)
base_roots=sorted((-int(q[0])*pow(int(q[1]),-1,p))%p
                  for q,n in factors if q.degree()==1)
assert base_roots==[2,9,19,28,36,42,43,45]
allrows=[]
for q,n in factors:
    rank0=next((k for k in (2,1) if any(v%q!=K(0) for v in minors(Mbar,k))),0)
    allrows.append((co(q),n,rank0,Fbar.derivative()%q!=K(0),exactbar%q==K(0)))
print('affine t=0 geometric joint census: irreducible coefficients, multiplicity, rank, smooth, represented in exact entry gcd',allrows,flush=True)
print('affine support counts: rational, extension',
      len(base_roots),sum(q.degree() for q,n in factors if q.degree()>1),flush=True)
print('specialized entry gcd factors',[(co(q),n) for q,n in gfactors(rank_zero)],flush=True)
print('specialized exact-axis entry-gcd factors',[(co(q),n) for q,n in gfactors(exactbar)],flush=True)

H=monic(mod(h))
assert co(H)==(14,14,1) and gfactors(H)==[(H,1)] and actual%H==K(0)
D=Fbar.derivative()%H
assert D!=K(0)
assert D.gcd(H)==K(1)
iv=D.inverse_mod(H)
assert D*iv%H==K(1)
c=-(Et%H)*iv%H
jet=[[(Mbar1[i][j]+c*Mbar[i][j].derivative())%H for j in range(3)] for i in range(4)]
mm=[g%H for g in minors(jet,3)]
print('one exact h-extension selector: F_r, implicit coefficient, first maximal minors',
      co(D),co(c),[co(g) for g in mm],flush=True)
print('h-extension first jet full column rank',any(v!=K(0) for v in mm),flush=True)
