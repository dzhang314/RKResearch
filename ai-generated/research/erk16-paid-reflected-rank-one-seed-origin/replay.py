#!/usr/bin/env python3
"""Exact paid Jacobi divided-difference norm and char-67 endpoint check."""
from flint import fmpq_poly as QP, fmpq as QQ, fmpq_mat
from math import gcd
from itertools import combinations, permutations
from hashlib import sha256
x=QP([0,1]); J6=QP([1,-33,319,-1287,2431,-2145,715])
Z=(x-1)*(2*x-1)*J6/1430
def strip(n):
 n=abs(int(n));assert n
 for p in (2,3,5,7,11,13):
  while n%p==0:n//=p
 return n
# The degree-seven Jacobi Gram is nonsingular in every paid field.
gram=fmpq_mat([[QQ(1, (i+j+2)*(i+j+3)) for j in range(7)] for i in range(7)])
assert gram.det() and strip(gram.det().numerator)==strip(gram.det().denominator)==1
D7=(2*x-1)*J6
assert D7.discriminant() and strip(D7.discriminant().numerator)==1
assert strip(D7[0].numerator)==strip(D7(1).numerator)==1
print("fixed beta Gram and all degree/endpoint/discriminant guards paid")

def run(m):
 m=m/m[m.degree()]; a=x%m; z=QP([0]);one=QP([1])
 def div(u,v):
  g,vi,_=v.xgcd(m);assert g==one
  return u*vi%m
 def times(u,v):return u*v%m
 def trim(L):
  while L and not L[-1]:L.pop()
  return L
 def rem(F,G):
  o=F[:];inv=div(one,G[-1])
  while len(o)>=len(G):
   pos=len(o)-len(G);c=times(o[-1],inv)
   for i,g in enumerate(G):o[pos+i]-=times(c,g)
   trim(o)
  return o
 def mul(F,G):
  l=[z for _ in range(len(F)+len(G)-1)]
  for i,f in enumerate(F):
   for j,g in enumerate(G):l[i+j]+=times(f,g)
  return trim(l)
 def res(F,G):
  if not G:return z
  f,g=len(F)-1,len(G)-1
  if g==0:return G[0]**f%m
  R=rem(F,G)
  if not R:return z
  return times((-1)**(f*g)*G[-1]**(f-len(R)+1),res(G,R))
 def quot(F,a):
  R=[z for _ in F[1:]]; R[-1]=F[-1]
  for j in range(len(R)-2,-1,-1):R[j]=F[j+1]+times(a,R[j+1])
  assert F[0]+times(a,R[0])==z
  return R
 f7=quot([QP([c]) for c in Z.coeffs()],a); f=quot(f7,one)
 assert len(f)==7 and f[-1]==one
 powers=[one]
 for i in range(8):powers.append(times(a,powers[-1]))
 def M(forward):
  G=[z for _ in range(7)]
  for j in range(7):
   for i in range(j+1,8):
    q=i-j
    weight=(one-powers[q])*(840//q) if forward else powers[q+1]*(840//(q+1))
    G[j]+=times(f7[i],weight)
  return trim(G)
 def norm(q):
  assert q and strip(q.denom())==1
  c=m.resultant(q);assert strip(c.denominator)==1
  return strip(c.numerator)
 def distinct(M):
  d=len(f)-1;tx=[QP([d])]
  for k in range(1,d):
   tx.append(-sum((times(f[d-i],tx[k-i]) for i in range(1,k)),z)-k*f[d-k])
  G=[one];tr=[z]
  for _ in range(d):
   G=rem(mul(G,M),f)
   tr.append(sum((times(g,tx[j]) for j,g in enumerate(G)),z))
  ch=[one]
  for i in range(1,d+1):
   ch.append(-sum((times(c,tr[i-j]) for j,c in enumerate(ch)),z)/i)
  H=list(reversed(ch));Hp=trim([i*H[i] for i in range(1,d+1)])
  return norm(res(H,Hp))
 rev=M(False);fwd=M(True)
 rev_eq=rev[:];rev_eq[0]-=sum(rev,z)
 return [distinct(rev),distinct(fwd),norm(res(f,trim(rev_eq)))]
ans={}
for tag,m in [('half',x-QQ(1,2)),('six',J6)]:
 ans[tag]=run(m)
for tag,data in ans.items():
 print(tag,'digits',[len(str(v)) for v in data], 'sha',[sha256(str(v).encode()).hexdigest() for v in data],flush=True)
 print('origin-contrast norm',data[2],flush=True)
print('origin seed reverse/forward gcds')
for a,b,target in [('half','six',1),('six','half',1),('six','six',67**2)]:
 g=gcd(ans[a][0],ans[b][1])
 assert g==target
 print(a,b,g,flush=True)

# Exact splitting field at the sole remaining origin-seed prime.
p=67
assert not any((t*t-t+32)%p==0 for t in range(p))
zero=(0,0);one=(1,0)
def add(a,b):return ((a[0]+b[0])%p,(a[1]+b[1])%p)
def neg(a):return (-a[0]%p,-a[1]%p)
def mul(a,b):
 aa,ab=a;ba,bb=b
 return ((aa*ba-32*ab*bb)%p,(aa*bb+ab*ba+ab*bb)%p)
def sc(a,c):return (a[0]*c%p,a[1]*c%p)
def intval(Q,a,offset):
 t=zero
 for i in range(5,-1,-1):
  t=add(mul(t,a),sc(Q[i],pow(i+offset,-1,p)))
 for _ in range(offset):t=mul(t,a)
 return t
def val(P,a):
 r=zero
 for c in reversed(P.coeffs()):r=add(mul(r,a),(int(c)%p,0))
 return r
S=[(18,0),(19,0),(34,0),(49,0),(50,0),(0,1),(1,66)]
assert len(set(S))==7 and one not in S and zero not in S
assert all(val(D7,a)==zero for a in S)
rev_n=fwd_n=joint_n=cases=0
for subset in combinations(range(7),4):
 Q=[one]
 for k in [one]+[S[j] for j in subset]:
  Q=[add(mul(a,neg(k)),b) for a,b in zip(Q+[zero],[zero]+Q)]
 rem=[j for j in range(7) if j not in subset]
 for a,b in permutations(rem,2):
  cases+=1
  rev=intval(Q,S[a],2)==zero
  fwd=intval(Q,S[b],1)==intval(Q,one,1)
  rev_n+=rev; fwd_n+=fwd; joint_n+=rev and fwd
assert (cases,rev_n,fwd_n,joint_n)==(210,4,2,0)
print("char 67: 210 ordered gates, 4 reverse zeros, 2 forward zeros, no joint zero")
