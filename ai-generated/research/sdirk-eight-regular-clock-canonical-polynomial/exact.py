"""Clock equations from the literal input-to-output factorial recurrence.
All checks take place in Z[g,u,v], not at sampled diagonal or ratio values."""
from pathlib import Path
from functools import lru_cache
from itertools import permutations
from math import prod
import importlib.util,os,sys,hashlib,json
from flint import fmpz_mpoly_ctx as C
R=C.get(('g','u','v')); g,u,v=R.gens()
A=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'
spec=importlib.util.spec_from_file_location('source_clock',A/'algebra.py');old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
@lru_cache(None)
def word(s,n):
 if not s:
  q,r=divmod(40320,n);assert not r;return R.constant(q)
 p=s[0];t=s[1:]
 if p=='I':return word(t,n)
 if p=='C':return word(t,n+1)
 q,r=divmod(word(t,n+1),R.constant(n));assert r.is_zero();return q-g*word(t,n)
def coeff(t):
 return g*g*(3*t-2*g),4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
def native(w):
 t=g*u;r=g*v;s,k=coeff(t);ss,kk=coeff(r)
 H=[('NC',s),('N',-s*(g+t)),('NN',-k)]
 R_=[('CN',-ss),('N',ss*(1-g-r)),('NN',-kk)]
 return sum(z*y*word(pre+w+post,1) for pre,z in H for post,y in R_)
def bases(w):
 e=['N','C',''];rows=[[native(x+w+y) for x in e]for y in e];return [rows[0],[a-b for a,b in zip(rows[2],rows[1])],rows[2]]
def calibrated(B,a,d):
 return [[B[0][0],B[0][1]-a*B[0][2]],[B[1][0]-d*B[2][0],B[1][1]-a*B[1][2]-d*B[2][1]+a*d*B[2][2]]]
def minor(M):
 return sum((-1)**sum(i>j for m,i in enumerate(p) for j in p[m+1:])*prod(M[i][j] for i,j in enumerate(p)) for p in permutations(range(len(M))))
def mix(B,T):return B[0][0]*T[1][1]+T[0][0]*B[1][1]-B[0][1]*T[1][0]-T[0][1]*B[1][0]
def run():
 bs=[bases(w)for w in ('','C','N')]
 A00,A10,A01,A11=([minor(t),mix(b,t),mix(c,t)]for (a,d) in [(0,0),(1,0),(0,1),(1,1)] for b,c,t in [[calibrated(B,a,d)for B in bs]])
 rows=[[f,z-f,q-f,e-z-q+f]for f,z,q,e in zip(A00,A10,A01,A11)]
 cq,other=old.core(g,u,v)
 for r,s in zip(rows,other):
  for a,b in zip(r,s):
   assert 16*a==g**12*b
 print('All 12 signed, ordinary/locally reflected bilinear coefficients from 8! times the true chronological word agree with the independent divided-power integral; 16 times each integer row coefficient equals g^12 times its archive coefficient.')
 co=[(-1)**j*minor([r[:j]+r[j+1:]for r in rows])for j in range(4)]
 assert all(4096*p==g**36*q for p,q in zip(co,cq))
 B0=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);H=168955354770571264
 div=H*B0**3
 N=cq[0]*cq[3]-cq[1]*cq[2];S,rem=divmod(N,div);assert rem.is_zero()
 chk=4**12*(co[0]*co[3]-co[1]*co[2]);assert chk==g**72*div*S
 sha=hashlib.sha256(repr(sorted((k,int(n))for k,n in S.to_dict().items())).encode()).hexdigest()
 assert sha==json.loads((A/'controls.json').read_text())['sha'];assert S.degrees()==(42,18,18)
 print('Primitive clock polynomial:',len(S.to_dict()),'nonzero integer coefficients, tridegree',S.degrees(),'source SHA256',sha)
 print('As an exact integer polynomial: 4^12 times the cofactor gate of the 8!-scaled physical cells = g^72 * 168955354770571264 * guard^3 * S. No rank, unequal-ratio or quadratic-defect assumption.')
 return rows,other,cq,S
if __name__=='__main__':run()
