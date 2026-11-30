from itertools import combinations
from functools import lru_cache
class P:
  n=4
  __slots__=('d',)
  def __init__(self,d):
    if isinstance(d,int):self.d={(0,)*self.n:d} if d else {}
    else:self.d=d
  def __add__(a,b):
    if not isinstance(b,P):b=P(b)
    if not a.d:return b
    if not b.d:return a
    out=a.d.copy()
    for t,c in b.d.items():
      v=out.get(t,0)+c
      if v:out[t]=v
      else:out.pop(t,None)
    return P(out)
  __radd__=__add__
  def __neg__(a):return P({t:-c for t,c in a.d.items()})
  def __sub__(a,b):return a+(-b)
  def __rsub__(a,b):return (-a)+b
  def __mul__(a,b):
    if isinstance(b,int):
      if b==0:return P(0)
      if b==1:return a
      return P({t:b*c for t,c in a.d.items()})
    if not a.d or not b.d:return P(0)
    out={}
    ga=out.get
    # Unroll the arity-critical exact convolution.
    for (i,j,k,l),c in a.d.items():
      for (r,u,v,w),d in b.d.items():
        x=(i+r,j+u,k+v,l+w)
        out[x]=ga(x,0)+c*d
    return P({t:c for t,c in out.items() if c})
  __rmul__=__mul__
  def __pow__(a,k):
    r=P(1)
    while k:
      if k%2:r=r*a
      k//=2
      if k:a=a*a
    return r
  def __bool__(a):return bool(a.d)
  def __eq__(a,b):
    if isinstance(b,int):b=P(b)
    return a.d==b.d
  def deg(a,i):return max((v[i] for v in a.d),default=-1)
  def coeffs(a,i):
    gs=[{} for _ in range(a.deg(i)+1)]
    for v,c in a.d.items():
      gs[v[i]][v[:i]+(0,)+v[i+1:]]=c
    return [P(h) for h in gs]
  def subvar(a,i,j):
    out={}
    for u,c in a.d.items():
      v=list(u);v[j]+=v[i];v[i]=0;v=tuple(v)
      out[v]=out.get(v,0)+c
    return P({t:c for t,c in out.items() if c})
  def monomial_div(a,i,h):
    out={}
    for t,c in a.d.items():
      assert t[i]>=h
      out[t[:i]+(t[i]-h,)+t[i+1:]]=c
    return P(out)
  def linear_div(a,i,k):
    # Synthetic division without repeated sparse polynomial operations:
    out={};rem={}
    for t,c in a.d.items():
      n=t[i]
      u=t[:i]+(0,)+t[i+1:]
      rem[u]=rem.get(u,0)+c*k**n
      for h in range(n-1,-1,-1):
        v=t[:i]+(h,)+t[i+1:]
        out[v]=out.get(v,0)+c*k**(n-1-h)
    return P({t:c for t,c in out.items() if c}),P({t:c for t,c in rem.items() if c})
  def specialize(a,r,u,p):
    out=[0]*(a.deg(0)+1)
    assert a.deg(1)==0
    rs=[pow(r,j,p) for j in range(a.deg(2)+1)]
    us=[pow(u,j,p) for j in range(a.deg(3)+1)]
    for (i,_,j,k),c in a.d.items():
      out[i]=(out[i]+c*rs[j]*us[k])%p
    return out
def var(i):
  return P({tuple(int(j==i) for j in range(4)):1})

def sylvester(f,g,i=1):
  a=f.coeffs(i)[::-1];b=g.coeffs(i)[::-1]
  m,n=len(a)-1,len(b)-1
  Z=P(0)
  rows=[[Z]*k+a+[Z]*(n-1-k) for k in range(n)]+[[Z]*k+b+[Z]*(m-1-k) for k in range(m)]
  return det(rows)
def det(A):
  n=len(A)
  if n==0:return P(1)
  # Sparse subset expansion; one exact coefficient ring determinant.
  pairs=[tuple((j,x) for j,x in enumerate(row) if x) for row in A]
  @lru_cache(None)
  def go(i,mask):
    if i==n:return P(1)
    v=P(0)
    for j,x in pairs[i]:
      if (mask>>j)&1:continue
      y=go(i+1,mask|(1<<j))
      if y:
        z=x*y
        v=v-z if (mask>>(j+1)).bit_count()%2 else v+z
    return v
  return go(0,0)
