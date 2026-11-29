from sympy.polys.fields import field
from sympy import QQ,factor
from math import prod
from trees import catalog
T,S=catalog(8)
K,w=field('w',QQ);O=K(1);Z=K(0);dou=lambda y:factor(y.as_expr())
v=w
A=[[],[2*O/3],[O/4,3*O/4],[O,-3*O,4*O],[-O,6*O,-4*O,O],[v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,-v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12],[(4*v**3-27*v*v+38*v-12)/12,-3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,-v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,O]]
C=[sum(r,Z)for r in A];R=[];J=[];D=[]
def dot(a,b):return sum((x*y for x,y in zip(a,b)if x and y),Z)
def ech(rows):
 p={}
 for r in rows:
  a=list(r)
  for j in range(len(a)):
   if not a[j]:continue
   if j not in p:p[j]=[x/a[j]for x in a];break
   e=a[j];a=[x-e*y if y else x for x,y in zip(a,p[j])]
 return p
def nu(M):
 p=ech(M);o=[]
 for k in range(len(M[0])):
  if k in p:continue
  a=[Z]*len(M[0]);a[k]=O
  for j in sorted(p,reverse=True):a[j]=-dot(p[j][j+1:],a[j+1:])
  o.append(a)
 return o
N7=S.index(8)
for t,k in zip(T[:N7],S[:N7]):
 r=[prod((J[j][i]for j in t),start=O)for i in range(7)]
 R.append(r);J.append([k*dot(a,r)for a in A]);D.append([a-(c**(k-1)if k>1 else O)for a,c in zip(r,C)])

E=[Z,Z,Z,2*O,O,Z,Z];hw=-(w*w-6*w+4)/(w*(w-2));hh=w*w*(w-1)*(w*w-6*w+4)/24
mix=[Z,Z,Z,2*hh,hh,hw,O]
u0=w*w*(w-1)*(w**3-2*w*w-14*w+32)/(24*(w-2));u1=w*w*(w-1)*(4*w**3-23*w*w+36*w-8)/(12*(w-2))
for i,(t,k)in enumerate(zip(T[:N7],S[:N7])):
 if k<=6 and(k<=5 or len(t)!=1):assert not dot(E,D[i])
 if all(S[j]<=4 for j in t):assert not dot(mix,D[i])
 if k==6 and len(t)==1:
  assert dot(mix,D[i])==u0*dot(E,D[i])
  assert dot(mix,[x*y for x,y in zip(D[i],C)])==u1*dot(E,D[i])
assert len(ech(D[:S.index(7)]))==5
Nt=S.index(6);old=[r+[Z if S[i]<5 else -(2*D[T.index((i,))][3]+D[T.index((i,))][4])/5]+[O/S[i]if S[i]==j else Z for j in range(1,6)]for i,r in enumerate(R[:Nt])]
piv=ech(old)
sol=[[Z]*5 for i in range(8)]
for j in range(7,-1,-1):
 for k in range(5):sol[j][k]=piv[j][8+k]-sum((c*t[k]for c,t in zip(piv[j][j+1:8],sol[j+1:])),Z)
print('l1(r) coeff', [dou(x)for x in sol[-1]])
from pathlib import Path
import json
def coeff(m):return [str(m.get((j,),0))for j in range(m.degree()+1)]if m else ['0']
def pack(m):return [coeff(m.numer),coeff(m.denom)]
ids=[i for i,k in enumerate(S)if k==6];ids=[ids[j]for j in [19,8,10]]
print('source ID & factors',ids,[dou(2*D[i][3]+D[i][4])for i in ids])
P6=[[sum((R[i][j]*sol[j][k]for j in range(7)),Z)for k in range(5)]for i in ids]
for i,p in zip(ids,P6):print(i,[dou(k)for k in p])
data={'B':[[pack(z)for z in r]for r in sol[:7]],'Lstar':[pack(z)for z in sol[7]],'source':ids,'Escalar':[str(dou(2*D[i][3]+D[i][4]))for i in ids],'P':[[pack(z)for z in r]for r in P6]}
assert json.loads(Path(__file__).with_name('head.json').read_text())==data

for i in range(Nt):
 source=Z if S[i]<5 else dot(E,D[T.index((i,))])/5
 for k in range(5):
  assert sum((R[i][j]*sol[j][k]for j in range(7)),Z)-source*sol[7][k]==(O/S[i]if S[i]==k+1 else Z)
L0=[Z,5*w/4,-5*(3*w+2)/12,5*(w+3)/16,-O/4]
assert L0==sol[-1]
print('actual seven-core rational-function flag rank five through six, all flat old mixture reductions, source projection identities, and all 17 basis solves verified.')
# Now replace physical incoming row 7 by an actual affine combination.
M=O+hw;A2=A[:6]+[[(x+hw*y)/M for x,y in zip(A[6],A[5]+[Z])]];cc=[sum(rr,Z)for rr in A2]
pnew=[rr.copy()for rr in sol[:7]];pnew[5]=[x-hw*y for x,y in zip(pnew[5],pnew[6])];pnew[6]=[M*x for x in pnew[6]]
J2=[];R2=[];N6=S.index(7);lz=w**3*(3*w*w-15*w+20)/48
assert (u0-hh)/M==lz
assert sum((a*w**(i+1)for i,a in enumerate(sol[7])),Z)==lz
for i,(t,k)in enumerate(zip(T[:N6],S[:N6])):
 row=[prod((J2[j][ii]for j in t),start=O)for ii in range(7)];R2.append(row)
 J2.append([k*dot(a,row)for a in A2])
 assert row[6]==(R[i][6]+hw*R[i][5])/M
 err=row[6]-(w**(k-1)if k>1 else O)
 assert err==(lz*dot(E,D[i])if k==6 else Z)
 if k<=5:
  for j in range(5):assert dot(row,[v[j]for v in pnew])==dot(R[i],[v[j]for v in sol[:7]])
print('released seventh physical donor: every tree through size six and every required decoder polynomial coefficient checked identically over Q(w).')
from fractions import Fraction as F
P5=[F(0),F(1,42),F(-1,3),F(4,3),F(-2),F(1)];P6=[F(0),F(-1,132),F(5,33),F(-10,11),F(25,11),F(-5,2),F(1)]
from math import factorial
for P0 in [P5,P6]:
 for j in range(4):
  assert sum(z*F(factorial(i+j),factorial(i+j+2))for i,z in enumerate(P0))==0
print('the two Jacobi generators are simultaneously orthogonal through degree three by exact rational moments.')
