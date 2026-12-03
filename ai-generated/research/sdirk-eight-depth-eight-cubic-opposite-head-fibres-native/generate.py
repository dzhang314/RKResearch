"""Regenerate the exact paid moment coefficients and the original rational Bezout pair."""
import argparse
from functools import lru_cache
from math import comb,factorial
from pathlib import Path
import sympy as s

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--emit',type=Path,help='write generated Lean sources into this directory')
ap.add_argument('--check',type=Path,help='compare generated source bytes against this directory')
args=ap.parse_args()
g,x,y=s.symbols('g x y')
ns='RKResearch.Certified.Graded.DepthEight.QuadraticKernel'
src={}

def ln(e):
    return str(s.expand(e)).replace('**','^').replace(' ','')
def hor(p):
    ar=list(reversed(s.Poly(p,g).all_coeffs()))
    v=str(ar[-1])
    for a in reversed(ar[:-1]):
        v=f'{a}+g*({v})'
    return v
def wrap(n,imports,body):
    src[n]='module\n\n'+imports+'\n\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'

@lru_cache(None)
def m(w,n):
    if not w:return s.Rational(1,n)
    z=w[0];r=w[1:]
    if z=='N':return s.expand(m(r,n+1)/n-g*m(r,n))
    return s.expand(m(r,n+1)-(x if z=='X' else y)*m(r,n))

for name,word in [('MM','NXNNNYN'),('MH','NXNNNNN'),('HM','NNNNNYN'),('HH','NNNNNNN')]:
    vs=['g']+(['x'] if 'X' in word else [])+(['y'] if 'Y' in word else [])
    aa=' '.join(vs)
    wordLean=','.join('.hop g' if c=='N' else '.mark '+c.lower() for c in word)
    p=s.Poly(40320*m(word,1),*map(s.Symbol,vs))
    assert all(z.is_Integer for z in p.coeffs())
    wrap('SDIRK8MiddleWord'+name,'public import RKCert.ReviewedNative.GradedShiftedWordMoments\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring','''open ShiftedWords
variable {K : Type*} [Field K]

def readNAME (ARGS : K) : K := POLY

set_option maxHeartbeats 2000000 in
theorem valueNAME [CharZero K] (ARGS : K) : 40320*model [WORD] 1=readNAME ARGS := by
  norm_num [model,readNAME]
  ring'''.replace('NAME',name).replace('ARGS',aa).replace('POLY',ln(p.as_expr())).replace('WORD',wordLean))

B=s.Matrix(3,3,lambda i,j:s.expand(sum(comb(3,k)*(-g)**(3-k)*s.Rational(10080*factorial(i)*factorial(j),factorial(i+j+k+1)) for k in range(4))))
assert B==B.transpose() and all(z.is_Integer for p in B for z in s.Poly(p,g).all_coeffs())
row=lambda r:'⟨'+','.join(ln(b) for b in r)+'⟩'
def rows(B):
    return '\n'.join('def row%d (g : K) : Triple K := %s'%(i,row(B.row(i))) for i in range(3))
wrap('SDIRK8MiddleMomentMatrix','public import RKCert.ReviewedNative.SDIRK8QuadraticEndProfile','''open ThreeCoordinateKernel
variable {K : Type*} [Field K]

'''+rows(B)+'''

def signal (g : K) (p : Triple K) : Triple K :=
  ⟨dot (row0 g) p,dot (row1 g) p,dot (row2 g) p⟩

def rawCubic (g x y : K) := dot (signal g (profile g x)) (profile g y)''')

V=B.row(0).cross(B.row(1))
X,Y,Z=V[0],g*V[1],g**2*V[2]
F=2*Y**2*Z-8*X*Z**2+6*X*Y*Z+12*X**2*Z+X**2*Y
c,P=s.Poly(B.det(),g).primitive()
d,Q=s.Poly(F,g).primitive()
assert P.degree()==9 and Q.degree()==22 and P.gcd(Q).degree()==0
A,C,one=s.gcdex(P.to_field(),Q.to_field());assert one.as_expr()==1
D=s.ilcm(*[int(v.q) for p in [A,C] for v in p.all_coeffs()])
A=A*D;C=C*D
assert s.Poly(A*P+C*Q,g).as_expr()==D and D>0
dat='''open ThreeCoordinateKernel
variable {K : Type*} [Field K]

def delta (g : K) : K := PP
def polar (g : K) : K := QQ

set_option maxHeartbeats 2000000 in
theorem det_control (g : K) :
    dot (row2 g) (cross (row0 g) (row1 g))=CC*delta g := by
  dsimp only [row0,row1,row2,dot,cross,delta]
  ring

set_option maxHeartbeats 2000000 in
theorem polar_control (g : K) :
    curve g (cross (row0 g) (row1 g))=DD*polar g := by
  dsimp only [row0,row1,curve,cross,polar]
  ring'''.replace('PP',hor(P)).replace('QQ',hor(Q)).replace('CC',str(c)).replace('DD',str(d))
wrap('SDIRK8MiddleKernelControls','public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix\nimport Mathlib.Tactic.Ring',dat)
be='''variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 4000000 in
theorem delta_polar_disjoint (g : K) (d : delta g=0) (p : polar g=0) : False := by
  have cert : (AA)*delta g+(CC)*polar g=(DD:K):=by
    unfold delta polar
    ring
  rw [d,p] at cert
  norm_num at cert'''.replace('AA',hor(A)).replace('CC',hor(C)).replace('DD',str(D))
wrap('SDIRK8MiddleKernelBezout','public import RKCert.ReviewedNative.SDIRK8MiddleKernelControls\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring',be)

if args.emit:
    args.emit.mkdir(parents=True,exist_ok=True)
for n,t in src.items():
    t=t.encode()
    if args.emit:(args.emit/(n+'.lean')).write_bytes(t)
    if args.check:assert (args.check/(n+'.lean')).read_bytes()==t,n
print('four exact seven-letter polynomials; six symmetric beta-integral entries; delta/polar degrees',P.degree(),Q.degree())
print('primitive contents',c,d,'; original integer Bezout cofactor degrees',A.degree(),C.degree(),'; nonzero constant digits',len(str(D)))
print(len(src),'byte-reconstructible Lean sources')

from hashlib import sha256
import json
asc=lambda a:[int(v) for v in reversed(s.Poly(a,g).all_coeffs())]
data=[[[asc(B[i,j]) for j in range(3)] for i in range(3)],asc(P),asc(Q),asc(A),asc(C),int(D)]
print('coefficient digest:',sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest())
