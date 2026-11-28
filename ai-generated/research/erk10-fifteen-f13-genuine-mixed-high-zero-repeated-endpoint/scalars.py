#!/usr/bin/env python3
"""Independent small rank certificates for the true mixed F13 six/seven charts."""
from itertools import permutations, combinations
from collections import Counter
p=13
F=tuple(range(p))
I=lambda t:pow(t%p,p-2,p)
def T(a,b):return tuple((x-y)%p for x,y in zip(a,b))
def M(c,a):return tuple(c*x%p for x in a)
def D(a,b):return sum(x*y for x,y in zip(a,b))%p
def prod(a):
 b=1
 for t in a:b=b*t%p
 return b
def mat(h):
 A=[list(a)for a in h]
 k=0
 for j in range(len(A[0])if A else 0):
  i=next((i for i in range(k,len(A))if A[i][j]),None)
  if i is None:continue
  A[k],A[i]=A[i],A[k]
  A[k]=list(M(I(A[k][j]),A[k]))
  for i in range(len(A)):
   if i!=k and A[i][j]:A[i]=list(T(A[i],M(A[i][j],A[k])))
  k+=1
 return k,A
def rank(a):return mat(a)[0]
def contained(e,d):return rank(e+[d])==rank(e)
def E(x):return tuple(pow(x,i,p)for i in range(1,5))
def J(x):return tuple(pow(x,i,p)*I(i)%p for i in range(2,6))
def Hprime(C,x):return prod([(x-y)%p for y in C if y!=x])
def moments(C,W):
 return tuple(sum(w*pow(x,k,p) for x,w in zip(C,W))%p for k in range(10))
def quad(c0):
 c=tuple(sorted(c0))
 A=[[pow(x,k,p)for x in c]+[I(k+1)]for k in range(len(c))]
 r,B=mat(A);assert r==len(c) and all(B[j][j]==1 for j in range(len(c)))
 W=tuple(b[-1]for b in B)
 return dict(zip(c,W)) if moments(c,W)==tuple(I(k)for k in range(1,11)) else None
def quads(n):
 return [w for C in combinations(range(2,13),n-1)if(w:=quad((0,1,*C))) is not None]

def prefix(events,init,anchor,jl):
 # Each event requires its D=J_i/lambda_i-J_anchor/lambda_anchor
 # to lie in the span of the previous physical input evaluations and psi.
 # On its first nontrivial active gate it pins psi up to scalar and the old span.
 es=list(map(E,init));psi=None
 for j,x in enumerate(events):
  d=T(jl[x],jl[anchor])
  if not contained(es,d):
   if psi is None:psi=d
   elif not contained(es+[psi],d):return j,False
  es.append(E(x))
 return len(events),True

def six(C,W):
 jl={x:M(W[x]*Hprime(C,x),J(x))for x in C}
 cnt=Counter();good=[]
 for a0 in permutations(x for x in C if x!=1):
  a=(*a0,1)
  for h0 in (0,1):
   for k in range(h0+1,6):
    cs=a[:k]+(a[h0],)+a[k:]
    if h0==0:i,ok=prefix(cs[1:],(),cs[1],jl)
    else:i,ok=prefix(cs[2:],(a[0],),a[0],jl)
    cnt[h0,k,i]+=1
    if ok:good.append((a,h0,k))
 print('six first failure at event, by dirty index and variation gap:')
 for key,n in sorted(cnt.items()):print(*key,n)
 print('six placements',sum(cnt.values()),'positive',len(good))
 assert sum(cnt.values())==1080 and not good
 return jl

def pure_seven(Ws,C,W,jl):
 survivors=[]
 for n,W7 in enumerate(Ws,1):
  C7=tuple(x for x in W7 if x)
  zeros=[x for x in C7 if not W7[x]]
  H1={x:Hprime(C7,x)for x in C7}
  if not zeros:
   s=[sum(pow(x,j,p)*I(W7[x]*H1[x]**2)for x in C7)%p for j in (0,1)]
   print('pure all-live mesh',n,'square receipts',s)
   assert any(s)
   continue
  assert len(zeros)==1
  g=zeros[0]
  assert set(C7)-{g}==set(C) and all(W7[x]==W[x]for x in C)
  cnt=Counter()
  for aa0 in permutations(x for x in C if x!=1):
   a=(*aa0,1)
   j,ok=prefix(a[1:],(a[0],),a[0],jl)
   cnt[j]+=1
   if ok:survivors.append((g,a))
  print('pure with zero mass',n,'ghost',g,'first failure at event',sorted(cnt.items()))
 print('pure zero mass compatible forward profiles',len(survivors))
 return survivors

def leak_seven(Ws):
 good=[]; ass=[]
 for n,W in enumerate(Ws,1):
  C=tuple(x for x in W if x);H={x:Hprime(C,x)for x in C}
  r={x:(x-1)*I(x*H[x])%p for x in C}
  assert all(sum(r[x]*pow(x,k,p)for x in C)%p==0 for k in range(1,6))
  assert not r[1] and all(r[x]for x in C if x!=1)
  rows=[[W[x]*pow(x,k,p)%p for x in C]for k in range(5)]
  q=rows+[[r[x]for x in C]]; rk,A=mat(q)
  assert rk==6
  piv=[next(i for i,z in enumerate(row)if z) for row in A]
  free=next(i for i in range(len(C))if i not in piv)
  l=[0]*len(C);l[free]=1
  for row,j in zip(A,piv):l[j]=-row[free]%p
  assert all(not D(row,l)for row in q)
  assert l!=[0]*len(C)
  ass.append(dict(zip(C,l)))
  for h in C:
   if h==1 or any(not W[x]for x in C if x!=h):continue
   a=sum(r[x]*(x-h)*I(W[x]*H[x])for x in C if x!=h)%p
   b=sum((x-h)*I(W[x]*H[x]**2)for x in C if x!=h)%p
   if a==b==0:good.append((n,h))
  print('leaking mesh',n,'clocks',C,'masses',tuple(W[x]for x in C),'lambda',tuple(l))
 print('leak nonzero weighted dirty pools' ,good)
 return ass,good

def run():
 A=quads(5);B=quads(6);W7=quads(7)
 assert not A and len(B)==1 and len(W7)==9
 W=B[0];C=tuple(x for x in W if x);assert C==(1,3,4,7,10,11)
 assert tuple(W[x]for x in C)==(3,7,8,4,8,7)
 jl=six(C,W)
 pure_seven(W7,C,W,jl)
 leak_seven(W7)
if __name__=='__main__':run()
