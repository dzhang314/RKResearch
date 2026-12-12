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
from flint import fmpq_poly,fmpz_poly
from math import lcm
x=fmpq_poly([0,1]);q=x*0
h=5808*x**4-4224*x**3+960*x*x-72*x+1
hi=fmpz_poly([int(c)for c in h.coeffs()])
p=47
assert len(hi.factor()[1])==1 and hi.factor()[1][0][0].degree()==4
assert hi(5)%p==0 and int(hi.derivative()(5))%p==25
def red(e):
 C=e.coeffs()
 if not C:return 0
 d=lcm(*(int(a.denominator)for a in C))
 k=0;dp=d
 while dp%p==0:dp//=p;k+=1
 tp=5;pk=p
 for j in range(k):
    a=int(hi(tp));assert a%pk==0
    tp+=(-a//pk*pow(int(hi.derivative()(5)),-1,p)%p)*pk
    pk*=p
 n=sum(int(v.numerator)*(d//int(v.denominator))*pow(tp,i,pk)for i,v in enumerate(C))%pk
 assert n%(pk//p)==0
 return (n//(pk//p))*pow(dp,-1,p)%p
def mul(a,b,k):
 C=[q]*(k+1)
 for i in range(k+1):
    if i>=len(a) or a[i]==0:continue
    for j in range(min(len(b),k+1-i)):
       if b[j]!=0:C[i+j]=(C[i+j]+a[i]*b[j])%h
 return C
def powers(a,k):
 T=[[fmpq_poly(1)]+[q]*k]
 for i in range(131):T.append(mul(T[-1],a,k))
 return T
def evalf(P,T,k):
 C=[q]*(k+1)
 for (i,j),v in P.items():
    if j<=k:
       for d in range(k+1-j):
          if T[i][d]!=0:C[d+j]+=v*T[i][d]
 return [u%h for u in C]
Fo=fmpq_poly([F.get((i,0),0)for i in range(127)])
assert Fo%h==0
Df=Fo.derivative()%h
di,rr,ww=Df.xgcd(h);assert di.degree()==0
inv=rr/di[0];assert red(Df)!=0
J=[x]
for n in range(1,5):
 T=powers(J,n)
 J.append((-evalf(F,T,n)[n]*inv)%h)
T=powers(J,4)
assert evalf(F,T,4)==[q]*5
M=[evalf(d,T,4)for d in Ms]
fl=sum(v*pow(5,i,p)for (i,j),v in F.items()if j==36)%p
assert fl!=0 and red(Df)==17
print('quartic centre t=5 residue: leader F in r and F_t',fl,red(Df))
print('exact coefficient representatives c0 through c4:',[str(c)for c in J])
print('integral clock coefficient reductions',[red(c)for c in J])
for j in range(5):
 V=[row[j]for row in M]
 R=reshape(list(map(red,V)))
 mi=[c%p for c in mins(R,3)]
 if j<4:assert all(c==0 for c in V)
 else:assert mi==[12,19,15,5]
 print('r-zero jet',j,'exact zeros',sum(c==0 for c in V),'residue rank',rank(R,p),
       'maximal minors',mi,flush=True)
