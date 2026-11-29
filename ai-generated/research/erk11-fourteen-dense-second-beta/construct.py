from mesh import weights,pressure,symbolic,sets
from nf import N,Q,init,make
from itertools import combinations
from math import factorial,prod
from mesh import catalog
from pathlib import Path
import json,sys
def dot(u,v):return sum((a*b for a,b in zip(u,v)if a and b),N())
def lin(A,b,n):
 basis={}
 for a,d in zip(A,b):
  r=[N(x)for x in (*a,d)]
  for j in range(n):
   v=r[j]
   if not v:continue
   if j not in basis:
    vi=v.inv();basis[j]=[x*vi for x in r];break
   r=[x-v*y for x,y in zip(r,basis[j])]
  else:
   assert not r[-1],('inconsistent',n,len(basis))
 ans=[N()]*n
 for j in sorted(basis,reverse=True):
  r=basis[j];ans[j]=r[-1]-dot(r[j+1:n],ans[j+1:])
 return ans,len(basis)
def profiles(A,n):
 T,S,cap=catalog(n);V=[];E=[]
 for t,s in zip(T,S):
  vv=[prod((E[k][i]for k in t),start=N(1))for i in range(len(A))]
  V.append(vv);E.append([s*dot(row,vv)for row in A]if s<n else [])
 return T,S,V
def inter(x,rr):
 z=N()
 for v in rr[::-1]:z=z*x+v
 return z
def build():
 F=Q;xs=sets()[1];W=weights([F(0),F(1),*xs]);Ac,Bc,C,D,xi=xs;z,pr=pressure(xs,W)
 pol=symbolic(xi,pr)[-1][0];assert pol.degree()==9;P=[int(v)for v in reversed(pol.all_coeffs())];init(P)
 th=make([0,1]+[0]*7,P[-1]);v=th*(12*th**2-45*th+40)/(15*(th-2)**2);lam=v**3*(3*v**2-15*v+20)/16;scale=xi/th
 assert inter(scale*v,pr)==lam*inter(2*scale,pr)
 print('exact root constraint. building prefix',flush=True)
 A=[[],[N(F(2,3))],[N(F(1,4)),N(F(3,4))],list(map(N,(1,-3,4))),list(map(N,(-1,6,-4,1))),
    [v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,-v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12],
    [(4*v**3-27*v*v+38*v-12)/12,-3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,-v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,N(1)]]
 _,S,V=profiles(A,5);r,h=lin(V,[th**s/s for s in S],7);assert h==7;A.append(r)
 A=[[a*scale for a in r]for r in A]
 _,S,V=profiles(A,6);ids=[i for i,s in enumerate(S)if s<=5];Pi=[]
 for j in range(5):
  ans,h=lin([V[i]for i in ids],[int(S[i]==j+1)for i in ids],8);assert h==8;Pi.append(ans)
 H=[[-dot(r,u)for r in Pi]+[N(1)]for s,u in zip(S,V)if s==6]
 # This full real algebraic prefix is paid for degree five by the local observation.
 assert all(u[-1]==xi**(s-1)for u,s in zip(V,S))
 x=[F(1),Ac,Ac,Bc,C,D,xi];yy=[1-z for z in x]
 w=[W[z]for z in x];w[1]=w[2]=W[Ac]/2
 Ms=[[N(wi*yi**j)for wi,yi in zip(w,yy)]for j in range(4)]
 U=[N()for _ in x];U[1]=-Ms[2][1]/4;U[2]=-U[1]
 K=[[N()for _ in x]for _ in x]
 def choose(i,goals,targets):
  taps,h=lin([u[:i]for u in goals],targets,i)
  K[i][:i]=taps;return h
 for i in range(1,len(x)):
  gs=Ms[:min(i,2)];target=[Ms[1][i]/3,Ms[2][i]/4+U[i]][:len(gs)]
  assert choose(i,gs,target)==min(i,2)
 # Effects of free taps into donor 2, or 3. Solve all six terminal equations on the actual H6 tests.
 vec={}
 for j in range(2,6):
  a,h=lin([r[:2]for r in Ms[:2]],[-r[j]for r in Ms[:2]],2);assert h==2
  z=a+[N()]*5;z[j]=N(1);vec[j]=z
 aT=[(i,j)for i in (3,4,5)for j in range(2,i)]
 R=[];rhs=[]
 for q,tar in [(Ms[2],[v/5 for v in Ms[3]]),(U,[N()]*7)]:
  err=[dot(r,q)-target for r,target in zip(K,tar)]
  for H0 in H:
   g=[inter(t,H0)for t in x];R.append([g[i]*dot(q,vec[j])for i,j in aT]);rhs.append(-dot(g,err))
 print('terminal rank solving',flush=True);sl,h=lin(R,rhs,len(aT));print('terminal',h,flush=True)
 for (i,j),alpha in zip(aT,sl):K[i]=[u+alpha*y for u,y in zip(K[i],vec[j])]
 # directly assemble strict physical coefficients
 c=x[::-1];out=[*A]
 for i,z in enumerate(c):
  high=[K[6-j][6-i]for j in range(i)]
  ds=[N(z**(k+1)/(k+1))-dot(high,[v**k for v in c])for k in range(5)]
  top=[dot(ds,[r[j]for r in Pi])for j in range(8)]
  if i==0:assert top==A[7]+[N()]
  else:top[7]+=high[0];out.append(top+high[1:])
 b=list(map(N,[W[0]]+[F(0)]*6+w[::-1]));assert len(out)==len(b)==14
 print('physical replay',flush=True)
 _,S,R=profiles(out,9)
 for i,(s,r)in enumerate(zip(S,R)):
  d=dot(r,b)-N(F(factorial(s-1),factorial(s+2)))
  if d:print('inconsistent rooted',i,s,flush=True);raise Exception
 ids=[i for i,s in enumerate(S)if s<=6]
 for j in range(6):
  sol,h=lin([R[i][:11]for i in ids],[int(S[i]==j+1) for i in ids],11);assert h==11
 print('WIN: all 486, dense first-eleven six functionals, both full rank',flush=True)
 return {'theta_minpoly_ascending':P,'A':[[v.serialize()for v in r]for r in out],'b':[v.serialize() for v in b]}
if __name__=='__main__':
 ans=build();s=json.dumps(ans,separators=(',',':'))+'\n'
 assert s==Path(__file__).with_name('literal.json').read_text()
 print('Literal reproduced byte for byte.')
