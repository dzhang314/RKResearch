from flint import arb as A,arb_mat as M,arb_poly as P,ctx
ctx.prec=1536
O,Z=A(1),A(0);X=P([Z,O])
def nz(z):assert 0 not in z,z;return z
def dot(u,v):return sum((a*b for a,b in zip(u,v)),Z)
def sole(a,b):return [u[0]for u in a.solve(M([[v]for v in b])).tolist()]
def hull0(xs):
 q=P([O])
 for x in xs:q*=X-x
 return q
def fit0(xs,ys):return P(sole(M([[t**j for j in range(len(xs))]for t in xs]),ys))
def pcompose(q,p):
 z=P([])
 for t in reversed(q.coeffs()):z=z*p+t
 return z
def bis(f,lo,hi,n=850):
 a=A(lo);b=A(hi);sg=f(a)>0;assert (sg and f(b)<0)or(f(a)<0 and f(b)>0)
 for i in range(n):
  t=(a+b)/2
  if 0 in f(t):break
  if (f(t)>0)==sg:a=t
  else:b=t
 return a.union(b)
class D:
 __slots__=('v','d')
 def __init__(a,v,ds=None):a.v=v;a.d=ds
 def __neg__(a):return D(-a.v,None if a.d is None else [-x for x in a.d])
 def __add__(a,b):
  if not isinstance(b,D):return D(a.v+b,a.d)
  if a.d is None:return D(a.v+b.v,b.d)
  if b.d is None:return D(a.v+b.v,a.d)
  return D(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,D):return D(a.v*b,None if a.d is None else [x*b for x in a.d])
  if a.d is None:return b*a.v
  if b.d is None:return a*b.v
  return D(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
 def inv(a):
  z=O/nz(a.v);return D(z,None if a.d is None else [-z*z*d for d in a.d])
 def __truediv__(a,b):return a*(b.inv()if isinstance(b,D)else O/b)
 def __rtruediv__(a,b):return a.inv()*b
 def __pow__(a,k):
  z=D(O)
  for _ in range(k):z=z*a
  return z
width=4
def dm(a):return a.d if a.d is not None else [Z]*width
def c(v):return v if isinstance(v,D)else D(v)
def lin(a,b):
 a=[[c(v)for v in row]for row in a];b=[c(z)for z in b];m=M([[t.v for t in row]for row in a]);q=sole(m,[z.v for z in b])
 if all(z.d is None for z in b)and all(z.d is None for row in a for z in row):return [D(x)for x in q]
 delta=m.solve(M([dm(t-sum((z*v for z,v in zip(row,q)),D(Z)))for t,row in zip(b,a)])).tolist()
 return [D(x,g)for x,g in zip(q,delta)]
def pp(p,t):
 t=c(t);v=D(Z)
 for z in p[::-1]:v=v*t+z
 return v
def add(p,q,fac=1):
 n=max(len(p),len(q));return [(p[i]if i<len(p)else D(Z))+(q[i]*fac if i<len(q)else D(Z))for i in range(n)]
def mul(p,q):
 a=[D(Z)]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
  for j,y in enumerate(q):a[i+j]=a[i+j]+x*y
 return a
def scale(p,v):return [v*z for z in p]
def prim(q):return [D(Z)]+[z/(i+1)for i,z in enumerate(q)]
def hull(xs):
 p=[D(O)]
 for x in xs:p=mul(p,[-x,D(O)])
 return p
def fit(xs,ys):return lin([[x**j for j in range(len(xs))]for x in xs],ys)
def divmon(p,q):
 v=p.copy();out=[D(Z)]*max(0,len(p)-len(q)+1)
 for i in reversed(range(len(out))):
  a=v[i+len(q)-1];out[i]=a
  for j,b in enumerate(q):v[i+j]=v[i+j]-a*b
 return out
