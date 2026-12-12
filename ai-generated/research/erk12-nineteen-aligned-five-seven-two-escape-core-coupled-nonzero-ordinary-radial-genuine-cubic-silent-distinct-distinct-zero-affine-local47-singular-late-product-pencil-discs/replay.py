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
from flint import fmpz_poly,fmpq_poly
from math import comb
from itertools import combinations
p=47
X=fmpz_poly([0,1]);zero=fmpz_poly();P=fmpz_mod_poly_ctx(p);Y=P.gen()
n=2112*X**4-1584*X**3+360*X*X-24*X
d=1584*X**4-1320*X**3+360*X*X-36*X+1
from flint import fmpz_mpoly
G=z['g']['C'].from_dict({(i,1):int(v) for i,v in enumerate(d.coeffs())} | {(i,0):-int(v) for i,v in enumerate(n.coeffs())})
assert z['g']['pi'].n%G==0
def how(q,N,it=0,ir=0):
 cs=[zero for _ in range(N+1)]
 for (i,j),c in q.items():
    if i>=it and j>=ir:
       k=j-ir;cs[k]=cs[k]+X**(i-it)*(c*comb(i,it)*comb(j,ir))
 return sum((a*n**i*d**(N-i)for i,a in enumerate(cs)),zero)
ff=how(F,36)
rr=[how(q,33)for q in Ms]
C=ff
for q in rr:C=C.gcd(q)

assert C.degree()==160
pairs=[(2,22),(10,7),(24,42)]
def root(q,t,r):
 return int(q(t))%p==0 and int(d(t))%p!=0 and (int(n(t))-r*int(d(t)))%p==0
good=[q for q,e in C.factor()[1]if q.degree()==9 and e==1 and all(root(q,*u)for u in pairs)]
assert len(good)==1
H=good[0]
assert ff%H==0 and all(q%H==0 for q in rr)
lead=int(H.leading_coefficient())%p
ds=[int(H.derivative()(t))%p for t,r in pairs]
assert lead!=0 or all(ds)
print('exact common t gcd degree and degree-9 factor:',C.degree(),H)
print('degree-9 leader and derivative residues',lead,ds)
def ev(q,t,r,it=0,ir=0):
 return sum(c*comb(i,it)*comb(j,ir)*pow(t,i-it,p)*pow(r,j-ir,p)
     for (i,j),c in q.items()if i>=it and j>=ir)%p
for t,r in pairs:
 f=ev(F,t,r)
 assert f==0 and ev(F,t,r,1,0)==ev(F,t,r,0,1)==0
 R=reshape([P(ev(q,t,r,1,0))+Y*ev(q,t,r,0,1)for q in Ms])
 G=P(0)
 for h in mins(R,3):G=G.gcd(h)
 N=reshape([ev(q,t,r,0,1)for q in Ms])
 mi=[a%p for a in mins(N,3)]
 assert G==1 and any(mi)
 print('residue, alias d/n units, rank-pencil gcd and maximal minors at infinity',
       (t,r),(int(d(t))%p,int(n(t))%p),G,mi)
