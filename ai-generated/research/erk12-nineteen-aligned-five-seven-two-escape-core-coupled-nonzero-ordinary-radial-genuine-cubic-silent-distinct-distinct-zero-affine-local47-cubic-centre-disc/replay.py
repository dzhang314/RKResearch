from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, permutations
from math import gcd,lcm
from collections import Counter
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b'
assert sha256(src.read_bytes()).hexdigest()=='8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
 exec(compile(src.read_text().split('\nfor ii in combinations(range(4),3):',1)[0],str(src),'exec'),z)
m,rf=z['M'],z['rd'](z['g']['Fcurve']).n
assert rf.degrees()==(126,36)
def primitive(Q):
 ds=[q.to_dict()for q in Q]
 den=lcm(*(int(c.denominator)for d in ds for c in d.values()))
 xs=[{ij:int(c.numerator)*(den//int(c.denominator))for ij,c in d.items()}for d in ds]
 co=gcd(*(c for d in xs for c in d.values()))
 assert co!=0
 return [{ij:c//co for ij,c in d.items()}for d in xs],(den,co)
Ms,(den,co)=primitive([v for row in m for v in row])
[F],_=primitive([rf])
def reshape(L):
 assert len(L)==12
 return [list(L[i:i+3])for i in range(0,12,3)]
def det(A):
 s=0
 for js in permutations(range(len(A))):
    v=1
    for i,j in enumerate(js):v*=A[i][j]
    s+=(-1 if sum(a>b for i,a in enumerate(js)for b in js[i+1:])%2 else 1)*v
 return s
def mins(A,k):
 return [det([[A[i][j]for j in J]for i in I])for I in combinations(range(len(A)),k)for J in combinations(range(len(A[0])),k)]
def rank(A,p):
 work=[list(a%p for a in row)for row in A]
 lead=0
 for j in range(len(work[0])):
    if lead==len(work):break
    w=next((i for i in range(lead,len(work))if work[i][j]!=0),None)
    if w is None:continue
    work[lead],work[w]=work[w],work[lead]
    u=pow(work[lead][j],-1,p)
    for i in range(lead+1,len(work)):
       a=u*work[i][j]%p
       if a:work[i]=[(k-a*l)%p for k,l in zip(work[i],work[lead])]
    lead+=1
 return lead
from flint import fmpq_poly, fmpz_poly
from math import gcd,lcm
x=fmpq_poly([0,1]); h=176*x**3-110*x*x+20*x-1
hp=fmpz_poly([int(v)for v in h.coeffs()]);p=47;t0=37;r0=18
assert len(hp.factor()[1])==1 and hp.factor()[1][0][0].degree()==3
assert hp(t0)%p==0 and hp.derivative()(t0)%p!=0
class E:
 def __init__(self,v=0):
    self.a=v.a if isinstance(v,E) else fmpq_poly(v)%h
 def __bool__(self):return self.a!=0
 def __add__(self,z):return E(self.a+E(z).a)
 __radd__=__add__
 def __neg__(self):return E(-self.a)
 def __sub__(self,z):return self+-E(z)
 def __rsub__(self,z):return E(z)+-self
 def __mul__(self,z):return E(self.a*E(z).a)
 __rmul__=__mul__
 def inv(self):
    u,v,w=self.a.xgcd(h)
    assert u.degree()==0 and u[0]!=0
    return E(v/u[0])
 def __eq__(self,z):return self.a==E(z).a
 def __repr__(self):return str(self.a)
t=E(x);powers=[E(1)]
for i in range(132):powers.append(powers[-1]*t)
def to_r(q):
 cs=[E()for _ in range(q.degrees()[1]+1)]
 for (i,j),z in q.to_dict().items():cs[j]+=powers[i]*E(z)
 return slim(cs)
def slim(L):
 while L and L[-1]==0:L.pop()
 return L
def trim(A,B):
 rb=B[-1].inv();A=A[:]
 for j in range(len(A)-len(B),-1,-1):
    v=A[j+len(B)-1]*rb
    if v!=0:
       for i,c in enumerate(B):A[i+j]-=v*c
 return slim(A)
def gcdp(A,B):
 while B:A,B=B,trim(A,B)
 v=A[-1].inv();return [c*v for c in A]
def red(e):
 co=e.a.coeffs()
 if not co:return 0
 d=lcm(*(int(q.denominator)for q in co))
 k=0;ds=d
 while ds%p==0:ds//=p;k+=1
 pp=p;a=t0
 for i in range(1,k+1):
    fa=int(hp(a)); assert fa%pp==0
    a+=pp*((-(fa//pp)*pow(int(hp.derivative()(t0))%p,-1,p))%p);pp*=p
 n=sum(int(q.numerator)*(d//int(q.denominator))*pow(a,i,pp)for i,q in enumerate(co))%pp
 assert n%(pp//p)==0
 return (n//(pp//p))*pow(ds,-1,p)%p
from flint import fmpz_mod_poly_ctx
P=fmpz_mod_poly_ctx(p)
FF=to_r(rf);A=FF
assert len(A)==37 and red(A[-1])!=0
fm=P([red(q)for q in A])
assert fm(r0)==0 and fm.derivative()(r0)!=0


for row in m:
 for q in row:
    A=gcdp(A,to_r(q))
    assert len(A)==14
res=P([red(q)for q in A])
assert res.degree()==13 and res.is_monic() and fm%res==0
assert res(r0)==0 and res.derivative()(r0)!=0
assert all(trim(AA,A)==[] for AA in [FF]+[to_r(q)for row in m for q in row])
print('exact monic common gcd degree 13 at cubic t: reduced r leader',red(FF[-1]),'and both F/G roots simple at 18')
def ev(d,dx=0,dy=0):
 return sum(c*(i if dx else 1)*(j if dy else 1)*pow(t0,i-dx,p)*pow(r0,j-dy,p)
           for (i,j),c in d.items() if i>=dx and j>=dy)%p
rl=sum(c*pow(t0,i,p)for (i,j),c in F.items()if j==36)%p
ft,fr=ev(F,1,0),ev(F,0,1)
assert rl==27 and (ft,fr)==(20,11)
slope=-ft*pow(fr,-1,p)%p
D=reshape([(ev(row,1,0)+slope*ev(row,0,1))%p for row in Ms])
md=[c%p for c in mins(D,3)]
assert any(md) and rank(D,p)==3
print('residue (37,18): F_t, F_r and tangent maximal minors',ft,fr,md)
