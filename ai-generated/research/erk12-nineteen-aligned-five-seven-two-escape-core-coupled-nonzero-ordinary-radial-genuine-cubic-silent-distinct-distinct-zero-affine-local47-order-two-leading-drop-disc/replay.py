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
from flint import fmpz_poly
from math import comb
p=47;t0,r0=3,14
g=z['g'];rd=z['rd'];bounded=g['B10'][2].n.factor()[1]
h=[c for c,e in bounded if c.degrees()==(13,3) and e==1]
assert len(h)==1
[G],_=primitive([rd(h[0]).n])
def dpoint(d,ix=0,iy=0):
 return sum(c*comb(i,ix)*comb(j,iy)*pow(t0,i-ix,p)*pow(r0,j-iy,p)
             for (i,j),c in d.items()if i>=ix and j>=iy)%p
print('degree-drop factor: residue F,G, transverse, partial G_r',dpoint(F),dpoint(G),
      (dpoint(F,1,0)*dpoint(G,0,1)-dpoint(F,0,1)*dpoint(G,1,0))%p,dpoint(G,0,1),flush=True)
assert dpoint(F)==dpoint(G)==0
T=fmpz_poly([0,1]);Z=fmpz_poly(0)
def coeff(d,N,ix=0,iy=0):
 assert max(j-iy for i,j in d)<=N
 A=[Z for _ in range(N+1)]
 for (i,j),c in d.items():
    if i>=ix and j>=iy:
       k=j-iy
       A[k]=A[k]+T**(i-ix)*(c*comb(i,ix)*comb(j,iy))
 return A
def pre(A,B):
 A=A[:];s=len(B)-1;g=B[-1]
 for k in range(len(A)-1,s-1,-1):
    u=A[k]
    A=[g*c for c in A[:k+1]]
    for j in range(s+1): A[k-s+j]-=u*B[j]
    assert A[-1]==0
    A.pop()
 return A
G0=coeff(G,3);F2=pre(coeff(F,36),G0)
assert len(F2)==3 and F2[-1]!=0
J=pre(G0,F2)
assert len(J)==2 and J[-1]!=0
D=J[0].gcd(J[1])
U,V=-J[0]//D,J[1]//D
print('centre recovered r candidates at t=3: lead G and numerator/denominator',
       int(G0[-1](3))%p,int(U(3))%p,int(V(3))%p,'degrees',U.degree(),V.degree(),flush=True)
if int(G0[-1](3))%p==0 or int(V(3))%p==0:
 raise SystemExit('no paid projective alias')
assert (int(U(3))-14*int(V(3)))%p==0
def ev(A):
 d=len(A)-1
 return sum((c*U**i*V**(d-i)for i,c in enumerate(A)),Z)
P=ev(G0).gcd(ev(F2))
assert P.degree()==286 and int(P(3))%p==0
print('auxiliary exact t eliminant degree',P.degree(),'at modulus',int(P(3))%p,flush=True)
P=ev(pre(coeff(F,36,0,0),G0)).gcd(P)
f_t=ev(pre(coeff(F,36,1,0),G0));f_r=ev(pre(coeff(F,36,0,1),G0))
for i,d in enumerate(Ms):
 P=P.gcd(ev(pre(coeff(d,33),G0)))
 u=ev(pre(coeff(d,33,1,0),G0));v=ev(pre(coeff(d,33,0,1),G0))
 P=P.gcd(u*f_r-v*f_t)
 print('M and first jet',i,'exact t gcd degree',P.degree(),'at t=3',int(P(3))%p,flush=True)
 assert P.degree()==179 and int(P(3))%p==0

L=P//P.gcd(P.derivative())
H=[a for a,e in L.factor()[1]if int(a(3))%p==0 and a.degree()==140 and int(a.derivative()(3))%p!=0]
assert len(H)==1 and P%H[0]==0
print('exact common t factor and mod derivative',H[0].degree(),int(H[0].derivative()(3))%p,flush=True)
J=35
assert dpoint(F,0,1)==J
fl=sum(c*pow(t0,i,p)for (i,j),c in F.items()if j==36)%p
assert fl==29
la=-dpoint(F,1,0)*pow(J,-1,p)%p
mu=-(dpoint(F,2,0)+la*dpoint(F,1,1)+la*la*dpoint(F,0,2))*pow(J,-1,p)%p
assert (la,mu)==(27,27)
D=reshape([(dpoint(q,2,0)+la*dpoint(q,1,1)+la*la*dpoint(q,0,2)+mu*dpoint(q,0,1))%p for q in Ms])
ms=[s%p for s in mins(D,3)]
assert ms==[23,46,21,20]
print('F r-leader, F_r, two clock jet reductions and second matrix maximal minors',fl,J,la,mu,ms,flush=True)
