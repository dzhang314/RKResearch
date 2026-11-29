"""Univariate rational-function proof of the sharp opening, for every guarded horizon."""
from pathlib import Path
from math import prod
import json,sys
def catalog(n):
 T=[()];S=[1]
 def part(k,j=0):
  if not k:yield ();return
  for i in range(j,len(S)):
   if S[i]>k:break
   for f in part(k-S[i],i):yield (i,)+f
 for j in range(2,n+1):
  q=list(part(j-1));T+=q;S+=[j]*len(q)
 return T,S
def dot(r,v,zero):return sum((a*b for a,b in zip(r,v)if a and b),zero)
def prof(A,n,O,Z):
 T,S=catalog(n);R=[];J=[]
 for t,s in zip(T,S):
  r=[prod((J[k][i]for k in t),start=O)for i in range(len(A))]
  R.append(r);J.append([s*dot(row,r,Z) for row in A]if s<n else [])
 return T,S,R
def solve(rows,y,n,O,Z):
 p={};piv=[]
 for row,target in zip(rows,y):
  r=list(row)+[target]
  for i in range(n):
   u=r[i]
   if not u:continue
   if i not in p:
    p[i]=[v/u for v in r];piv.append(u);break
   r=[a-u*b if b else a for a,b in zip(r,p[i])]
  else:assert not r[-1]
 assert len(p)==n
 w=[Z]*n
 for j in sorted(p,reverse=True):w[j]=p[j][-1]-dot(p[j][j+1:n],w[j+1:],Z)
 return w,piv
def create():
 from sympy.polys.fields import field
 from sympy import QQ
 K,t=field('t',QQ);Q=lambda n,d=1:K(n)/K(d);O,Z=Q(1),Q(0)
 v=t*(12*t*t-45*t+40)/(15*(t-2)**2);lam=v**3*(3*v**2-15*v+20)/16
 A=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-3*O,4*O],[-O,6*O,-4*O,O],
    [v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,-v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12],
    [(4*v**3-27*v*v+38*v-12)/12,-3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,-v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,O]]
 _,S,R=prof(A,5,O,Z);r,guard=solve(R,[t**s/s for s in S],7,O,Z);A.append(r)
 T,S,R=prof(A,6,O,Z);lo=[i for i,s in enumerate(S)if s<=5];Pi=[]
 for j in range(5):
  a,g=solve([R[i]for i in lo],[Q(int(S[i]==j+1))for i in lo],8,O,Z);Pi.append(a);guard+=g
 assert [sum((t**k*Pi[k][i]for k in range(5)),Z)for i in range(8)]==[Z]*7+[O]
 assert [sum((t**(k+1)*Pi[k][i]/(k+1)for k in range(5)),Z)for i in range(8)]==A[-1]+[Z]
 assert Pi[0]==[O]+[Z]*7
 def ev(p,x):return sum((u*x**j for j,u in enumerate(p)),Z)
 for s,r in zip(S,R):
  assert r[-1]==t**(s-1)
  if s==6:
   d=[-dot(row,r,Z)for row in Pi]+[O];assert not d[0] and not ev(d,t) and ev(d,v)==lam*ev(d,Q(2))
 def coeff(p):
  if not p:return [0]
  return [str(p.get((i,),0))for i in range(p.degree()+1)]
 def pack(q):return [coeff(q.numer),coeff(q.denom)]
 result={'A':[[pack(u)for u in row]for row in A],'Pi':[[pack(u)for u in row]for row in Pi],'pivots':[pack(u)for u in sorted(set(guard),key=str)]}
 print('Symbolic univariate rational identities: eight physical opening rows, honest merged horizon, all 17 dense-five and all 20 sixth-grade source constraints, plus exact origin/merge maps. Distinct guarded pivot functions:',len(result['pivots']),flush=True)
 return result
if __name__=='__main__':
 s=json.dumps(create(),separators=(',',':'))+'\n';p=Path(__file__).with_name('opening.json')
 if '--write' in sys.argv:p.write_text(s)
 else:assert s==p.read_text()
