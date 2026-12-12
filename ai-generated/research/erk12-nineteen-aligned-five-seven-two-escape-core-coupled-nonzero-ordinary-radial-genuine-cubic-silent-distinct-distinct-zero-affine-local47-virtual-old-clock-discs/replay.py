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
from flint import fmpz_mod_poly_ctx
p=47;P=fmpz_mod_poly_ctx(p);X=P.gen()
g,rd,A=z['g'],z['rd'],z['A']
x=A.x
old=A.init_rows([])
checks=[];at1=[]
for j,row in enumerate(old):
 if j==3:
    h=15*(x-2)*(A.f(x)-A.f(x))
 else:
    h=A.EE[j]+A.FF[j]*A.f(x)
    if j==2:h+=A.P-A.m*A.f(x)-A.W(x,A.f(x))
 checks.append((h%A.Q)==A.R.zero)
 at1.append(h(A.K.one)==A.K.zero)
print('exact calibrated tap remainders on Q and at literal 1:',checks,at1,flush=True)
assert all(checks) and all(at1)
assert A.Q==z['cp'](g['Q'])
assert (g['Hg']-g['f']*g['Dg'])%( (g['x']-1)*g['Q'])==0
def ev(d,t,r,dx=0,dy=0):
 return sum(c*(i if dx else 1)*(j if dy else 1)*pow(t,i-dx,p)*pow(r,j-dy,p)
           for (i,j),c in d.items()if i>=dx and j>=dy)%p
def vv_d(poly,t,r):
 return ev(primitive([poly])[0][0],t,r)
def valZ(poly,t,r):
 return ev(poly.to_dict(),t,r)
def valRF(u,t,r):
 d=valZ(u.d,t,r)
 assert d!=0
 return valZ(u.n,t,r)*pow(d,-1,p)%p
def pp(u,t,r):
 return P([valRF(q,t,r)for q in u.a])
def cy(q,t,r):
 assert q.b==0
 return vv_d(q.a.d,t,r)
all_old_coeffs=[c for row in old for p0 in row for c in p0.values()]
for p0 in [A.Q,A.P,A.m,A.f(x),A.W(x,A.f(x)),*A.EE,*A.FF]:
 all_old_coeffs+=list(p0.values())
nrm=g['norm'](g['B10'],g['Q'])
G1=[f for f,e in nrm.n.factor()[1]if f.degrees()==(26,6)and e==1]
assert len(G1)==1
j0,j1=g['sqrs'][0][0],g['sqrs'][0][1]
x0=-j0/j1
n1=g['B10'](g['RF'](1))
G2=[f for f,e in n1.n.factor()[1]if f.degrees()==(13,3)and e==1]
assert len(G2)==1
assert g['norm'](g['XP']([j0,j1]),g['B10'])==g['sqs'][0]
assert g['sqs'][0].n%g['Fcurve']==0
for t,r,G in [(37,15,G1[0]),(41,43,G2[0])]:
 assert ev(F,t,r)==vv_d(rd(G).n,t,r)==0
 ft,fr=ev(F,t,r,dx=1),ev(F,t,r,dy=1)
 [GG],_=primitive([rd(G).n])
 gt,gr=ev(GG,t,r,dx=1),ev(GG,t,r,dy=1)
 jac=(ft*gr-fr*gt)%p
 assert jac==(9 if t==37 else 17)
 assert all(cy(c,t,r)!=0 for c in all_old_coeffs)
 print((t,r),'transverse Jacobian',jac,'and all',len(all_old_coeffs),'old coefficient denominators nonzero',flush=True)
 Q=pp(g['Q'],t,r);B10=pp(g['B10'],t,r)
 witness=valRF(x0,t,r);D,Pplus=pp(g['Dg'],t,r),pp(g['Cp'],t,r)
 Jval=Q.gcd(B10)
 guards=[valZ(u,t,r)for u in (g['sqs'][0].d,j0.d,j1.d,j1.n,nrm.d,n1.d)]
 consts=[vv_d(z[k],t,r)for k in ('d','gg','j_1','dd')]
 assert all(guards) and all(consts)
 print('guards norm,q0d,q1d,q1n,NormQd,B10(1)d:',guards,'d/gg/J1/Jdenom:',consts,flush=True)
 assert B10.degree()==Q.degree()==2 and B10(witness)==0 and B10.derivative()(witness)!=0
 if t==37:assert witness==21 and Jval==X-21
 else:assert witness==1 and Jval.degree()==0
 print('reduction: B10/Q',B10,Q,'gcd',Jval,'X10 and B10 derivative',witness,int(B10.derivative()(witness)),flush=True)
 assert fr!=0
 C=reshape([(ev(d,t,r,dx=1)-ft*pow(fr,-1,p)*ev(d,t,r,dy=1))%p for d in Ms])
 md=[a%p for a in mins(C,3)]
 assert any(md) and rank(C,p)==3
 print('F_r and tangent minors',fr,md,flush=True)
