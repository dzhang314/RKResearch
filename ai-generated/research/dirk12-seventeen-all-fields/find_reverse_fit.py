"""Search fixed 17-stage Boole fits over a prime field, without dividing by scores."""
from itertools import combinations,permutations
from math import prod,isqrt
from functools import cache
from random import Random
from collections import Counter
from pathlib import Path
from sys import argv
import json
P=int(argv[1]); LIMIT=int(argv[2]); assert P>=13 and all(P%d for d in range(2,isqrt(P)+1))
I=pow(2,-1,P);J=pow(3,-1,P);R=pow(4,-1,P);H=pow(5,-1,P);S=pow(6,-1,P)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%P
def af(A,b,n):
 M=[list(x)+[y] for x,y in zip(A,b,strict=True)]; i=0; piv=[]
 for k in range(n):
  j=next((j for j in range(i,len(M)) if M[j][k]),None)
  if j is None:continue
  M[i],M[j]=M[j],M[i];u=pow(M[i][k],-1,P);M[i]=[u*x%P for x in M[i]]
  for j in range(len(M)):
   if j!=i and M[j][k]:
    u=M[j][k];M[j]=[(a-u*b)%P for a,b in zip(M[j],M[i],strict=True)]
  piv.append(k);i+=1
 if any(r[-1] for r in M[i:]):return None
 w=[0]*n;K=[]
 for j,k in enumerate(piv):w[k]=M[j][-1]
 for k in range(n):
  if k not in piv:
   r=[0]*n;r[k]=1
   for j,l in enumerate(piv):r[l]=-M[j][k]%P
   K.append(r)
 return w,K
def mesh_weights(X):
 W={}
 inv=[pow(j+1,-1,P)for j in range(12)]
 for x in X:
  u=[1]
  for z in X:
   if z!=x:u=[(a-z*b)%P for a,b in zip([0]+u,u+[0],strict=True)]
  W[x]=dot(inv,u)*pow(prod(x-z for z in X if z!=x)%P,-1,P)%P
 return W
copies=(2*J%P,I,J);pins={0,1,*copies}; n=11
pool=sorted(set(range(P))-pins);C=Counter()
def meshes():
 if not LIMIT:yield from combinations(pool,7);return
 rng=Random(13017)
 q=set()
 for _ in range(LIMIT):
  S=tuple(sorted(rng.sample(pool,7)))
  if S not in q:yield S;q.add(S)
for L in meshes():
 X=sorted(pins|set(L));U=[x for x in X if x not in (0,1)]
 W=mesh_weights(X);y={x:(1-x)%P for x in X}
 C['mesh']+=1
 if W[1]==0:C['zero terminal']+=1;continue
 g={x:pow(x*prod(x-v for v in U if x!=v)%P,-1,P)for x in U}
 WT={x:[W[x]*pow(y[x],k,P)%P for k in range(6)]for x in X}
 F={x:x*prod(x-o for o in copies)%P for x in X}
 for a,b in permutations(L,2):
  q1=W[a]*pow(y[a],3,P)*S*pow(g[a],-1,P)%P
  q2=[W[b]*pow(y[b],3,P)*S]
  if y[b] in ((-y[a])%P,2*y[a]%P) or not W[b]:
   q2.append(W[b]*y[b]*y[a]**2*S)
  for q in {q%P for q in q2}:
   B=(q*pow(g[b],-1,P)-q1)*pow((b-a)%P,-1,P)%P;A=(q1-B*a)%P
   G={x:(A+B*x)*g[x]%P for x in U};G[1]=0
   xg={x:x*G[x]%P for x in G}
   @cache
   def row(E):
    z=E[-1];t=y[z];w=WT[z]
    M=[[WT[x][j]for x in E]for j in range(4)]+[[G[x]for x in E]]
    T=[w[1],w[2]*I%P,(w[3]*J+G[z])%P,(w[4]*R+3*t*G[z]*I)%P,t*G[z]*I%P]
    q=af(M,T,len(E))
    if q is None:return None
    a,ker=q;v4=[WT[x][4]for x in E];vg=[xg[x]for x in E]
    return (a,ker,((dot(a,v4)-w[5]*H)%P,dot(a,vg)),[(dot(u,v4),dot(u,vg))for u in ker])
   def walk(e,rest):
    T=row(e)
    if T is None:return None
    if rest:
     for x in rest:
      if (q:=walk((*e,x),tuple(z for z in rest if x!=z))) is not None:return q
     return None
    e=(*e,*copies); Z=[]
    for i in range(1,len(e)+1):
     q=row(e[:i])
     if q is None:return None
     Z.append(q)
    C['complete low fits']+=1
    col=[(i,x,j,u)for i,(x,(a,L,b,K))in enumerate(zip(e,Z,strict=True))if F[x] for j,u in enumerate(K)]
    M=[];B=[]
    for poly in range(3):
     for k in range(2):
      B.append(-sum(pow(x,poly,P)*F[x]*a[2][k]for x,a in zip(e,Z,strict=True))%P)
      M.append([pow(x,poly,P)*F[x]*u[k]%P for i,x,j,u in col])
    q=af(M,B,len(col))
    if q is None:return None
    K=[a[0][:] for a in Z]
    for t,(i,x,j,u)in zip(q[0],col,strict=True):
     K[i]=[(v+t*b)%P for v,b in zip(K[i],Z[i][1][j],strict=True)]
    return dict(x=e,w=[W[z]for z in e],w0=W[0],K=[v+[0]*(n-i-1)for i,v in enumerate(K)],G=[G[z]for z in e])
   C['first pair/G']+=1
   if row((1,a,b)) is not None:
    if (win:=walk((1,a,b),tuple(z for z in L if z not in (a,b)))) is not None:
     print('found at prime',P,'mesh',X,'causal',win['x'],'unscored',tuple(x for x in X if not W[x]),'counts',dict(C),flush=True)
     Path(f'finite{P}-boole17-K.json').write_text(json.dumps(win,separators=(',',':'))+'\n')
     raise SystemExit(0)
   row.cache_clear()
print('no hit at prime',P,'counts',dict(C),flush=True)
