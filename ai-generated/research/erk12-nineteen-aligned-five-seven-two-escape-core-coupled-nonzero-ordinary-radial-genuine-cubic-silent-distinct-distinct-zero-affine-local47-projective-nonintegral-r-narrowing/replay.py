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
 exec(compile(src.read_text().split('\nfrom fractions import Fraction',1)[0],str(src),'exec'),z)
m,rf,ns=z['M'],z['rd'](z['g']['Fcurve']).n,z['ns']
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


from flint import fmpz_mod_poly_ctx
p=47;P0=fmpz_mod_poly_ctx(p);X=P0.gen()
assert max(j for i,j in F)==36 and all(max(j for i,j in d)==33 for d in Ms)
def spec(d,t,n):
 c=[0]*(n+1)
 for (i,j),v in d.items():c[j]=(c[j]+v*pow(t,i,p))%p
 return P0(c)
f30=spec(F,30,36)
assert not F.get((0,36),0)%p and not F.get((1,36),0)%p
assert f30[36]==0
common=[]
for q0 in ns[:2]:
 [d0],_=primitive([q0])
 assert max(j for i,j in d0)==99
 assert not d0.get((0,99),0)%p and not d0.get((1,99),0)%p
 g0=spec(d0,30,99)
 common.append(f30.gcd(g0).degree())
assert all(d>0 for d in common)
print('r-leader and two reciprocal top-coefficient t² checks: pass; finite t=30 gcd degrees',common)
R30=reshape([int(spec(d,30,33)[33])for d in Ms])
m30=[v%p for v in mins(R30,3)]
assert m30==[4,35,4,5]
print('projective (30,0) common-matrix maximal minors',m30)
from flint import fmpq_poly,fmpz_poly
from math import lcm
x=fmpq_poly([0,1]);q=x*0
h=384*x**8+2112*x**7+5600*x**6+10064*x**5+13076*x**4+11824*x**3+8107*x*x+3078*x+235
hi=fmpz_poly([int(c)for c in h.coeffs()])
p=47
assert len(hi.factor()[1])==1 and hi.factor()[1][0][0].degree()==8
assert hi(0)%p==0 and hi.derivative()(0)%p==23
F={(36-j,i):c for (i,j),c in F.items()}
Ms=[{(33-j,i):c for (i,j),c in d.items()}for d in Ms]
dig={}
def lift(k):
 if k in dig:return dig[k]
 a=0;mod=p
 while mod<p**k:
    f=int(hi(a));assert f%mod==0
    a+=(-f//mod*pow(int(hi.derivative()(a)),-1,p)%p)*mod;mod*=p
 dig[k]=(a,mod)
 return a,mod
def val(e):
 if e==0:return (None,0)
 C=e.coeffs();den=lcm(*(int(v.denominator)for v in C))
 k=0;d=den
 while d%p==0:k+=1;d//=p
 b,m=lift(k+15)
 n=sum(int(v.numerator)*(den//int(v.denominator))*pow(b,i,m)for i,v in enumerate(C))%m
 if n==0:return (15,0)
 j=0
 while n%p==0:j+=1;n//=p
 assert j>=k
 return j-k,n*pow(d,-1,p)%p
def mul(a,b,k):
 C=[q]*(k+1)
 for i in range(k+1):
    if i>=len(a) or a[i]==0:continue
    for j in range(min(len(b),k+1-i)):
       if b[j]!=0:C[i+j]=(C[i+j]+a[i]*b[j])%h
 return C
def powers(a,k):
 T=[[fmpq_poly(1)]+[q]*k]
 for i in range(36):T.append(mul(T[-1],a,k))
 return T
def evalf(P,T,k):
 C=[q]*(k+1)
 for (i,j),v in P.items():
    if j<=k:
       for d in range(k+1-j):
          if T[i][d]!=0:C[d+j]+=v*T[i][d]
 return [u%h for u in C]
Fo=fmpq_poly([F.get((i,0),0)for i in range(37)])
assert Fo%h==0
Df=Fo.derivative()%h
di,rr,ww=Df.xgcd(h);assert di.degree()==0
inv=rr/di[0];assert val(Df)[0]==0
J=[x]
for n in range(1,3):
 T=powers(J,n)
 J.append((-evalf(F,T,n)[n]*inv)%h)
T=powers(J,2)
assert evalf(F,T,2)==[q]*3
M=[evalf(d,T,2)for d in Ms]


assert [val(c)for c in [Df]+J]==[(0,26),(1,10),(1,15),(0,27)]
print('exact octic centre: F_w and w(t) coefficient (valuation,residue unit) data', [val(c)for c in [Df]+J])
Z=[]
for j in range(3):
 V=[val(row[j])for row in M]
 vn=min((i for i,_ in V if i is not None),default=None)
 A=reshape([u if i==vn else 0 for i,u in V])
 mi=[v%p for v in mins(A,3)]
 assert vn==2-j and rank(A,p)==3
 Z.append([u if i==vn else 0 for i,u in V])
 print('projective matrix jet',j,'valuation',vn,'unit minor residues',mi,flush=True)
E=reshape([P0(a)+b*X+c*X**2 for a,b,c in zip(*Z)])
G=P0(0)
for g in mins(E,3):G=G.gcd(g)
assert G==(X+33)**6
print('projective (0,0) at v(t)=1: gcd of maximal-minor residue jets',G,
      '; forced (t/47,47r)=(14,33) mod47',flush=True)
