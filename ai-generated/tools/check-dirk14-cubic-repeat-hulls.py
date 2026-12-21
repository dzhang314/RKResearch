"""Exact checks for DIRK14 fifth-origin repeat clocks.

SymPy isolates the scale roots over QQ. Floating-point roots only seed
brackets; the proof verifies each bracket and each tensor minor with
outward-rounded dyadic arithmetic. Requires sympy and mpmath.
"""
from itertools import combinations, permutations
import sympy as s
import mpmath as mp
# Every endpoint is an integer multiple of 2^-256. Round outward.
scale=1 << 256
class Box:
 def __init__(self,lo,hi): self.lo,self.hi=lo,hi
 def __add__(u,v):
  if not isinstance(v,Box): v=I(v)
  return Box(u.lo+v.lo,u.hi+v.hi)
 __radd__=__add__
 def __neg__(u): return Box(-u.hi,-u.lo)
 def __sub__(u,v): return u+-v
 def __rsub__(u,v): return v+-u
 def __mul__(u,v):
  if not isinstance(v,Box): v=I(v)
  z=[a*b for a in (u.lo,u.hi) for b in (v.lo,v.hi)]
  return Box(min(z)//scale,-(-max(z)//scale))
 __rmul__=__mul__
 def __truediv__(u,v):
  if not isinstance(v,Box): v=I(v)
  assert valid(v)
  z=[(a*scale,b) for a in (u.lo,u.hi) for b in (v.lo,v.hi)]
  return Box(min(a//b for a,b in z),max(-((-a)//b) for a,b in z))
 def __lt__(u,v):
  if not isinstance(v,Box): v=I(v)
  return u.hi<v.lo
 def __gt__(u,v):
  if not isinstance(v,Box): v=I(v)
  return u.lo>v.hi
 @property
 def mid(u):
  m=(u.lo+u.hi)//2
  return Box(m,m)
 def __float__(u):return (u.lo+u.hi)/(2*scale)
def I(a):
 a=s.Rational(a)
 n,d=int(a.p)*scale,int(a.q)
 return Box(n//d,-(-n//d))
def valid(x): return x.lo>0 or x.hi<0
X,t=s.symbols('X t')
def D(k): return s.Poly(s.jacobi(k,1,1,2*X-1),X).monic().as_expr()
def pol(f,x): return [I(v) for v in reversed(s.Poly(f,x).all_coeffs())]
def ev(a,x):
 r=I(0)
 for v in reversed(a): r=r*x+v
 return r
def mul(a,b):
 p=[I(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):p[i+j]+=x*y
 return p
def J(a):return [I(0)]+[v/(i+1) for i,v in enumerate(a)]
def der(a):return [i*v for i,v in enumerate(a) if i]
def ref(a):
 p=[I(0)]*len(a)
 for i,v in enumerate(a):
  for j in range(i+1):p[j]+=(-1)**j*int(s.binomial(i,j))*v
 return p
def basis(a,c):
 p=mul([I(0),-a,I(1)],[I(0),-a,I(1)])
 P=[[I(0)]*i+p for i in range(3)]
 V=[c*ev(d6,c)*ev(J(z),a)-a*ev(d6,a)*ev(J(z),c) for z in P]
 k=max((i for i in range(3) if valid(V[i])),key=lambda i:abs(float(V[i].mid)))
 V=[v/V[k] for v in V]
 return [mul(p,[V[k] if k0==i else -V[i] if k0==k else I(0) for k0 in range(3)]) for i in range(3) if i!=k]
def det(a):
 z=I(0)
 for p in permutations(range(len(a))):
  r=I((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p))))
  for i,j in enumerate(p):r*=a[i][j]
  z+=r
 return z
def sign(v):
 return int(v>0)-int(v<0)
def hull(a,b):return Box(a.lo,b.hi)
d6=pol(D(6),X);d5=pol(D(5),X)
def check_hulls(total, product):
 Q=(X-t)*(X**2-total*t*X+product*t*t)
 rem=[s.rem(v,Q,X) for v in (D(6),D(5),X*D(6))]
 H=s.Matrix([[s.expand(z).coeff(X,i) for z in rem] for i in range(3)])
 f=s.Poly(H.det(method='domain-ge'),t)
 count=0
 for (l,r),mult in f.intervals(eps=s.Rational(1,10**58)):
  assert mult==1
  T=hull(I(l),I(r))
  h=[[ev(pol(H[i,j],t),T) for j in range(3)] for i in range(3)]
  for i,j in combinations(range(3),2):
   a,b,c=h[i]; d,e,g=h[j]; delta=a*e-b*d
   if valid(delta):break
  else: raise AssertionError('singular')
  tau=(c*e-b*g)/delta; k=(a*g-c*d)/delta
  p=[-tau*x-k*(d5[i] if i<len(d5) else 0) for i,x in enumerate(d6)]+[I(0)]
  for i,x in enumerate(d6):p[i+1]+=x
  rough=mp.polyroots([float(x.mid) for x in reversed(p)],maxsteps=500,error=False)
  boxes=[]
  for z in sorted(float(r) for r in rough):
   lo,hi=I(str(z-1e-6)),I(str(z+1e-6))
   lsg=sign(ev(p,lo));rsg=sign(ev(p,hi));assert lsg*rsg==-1
   for _ in range(115):
    m=((lo+hi)/2).mid
    sg=sign(ev(p,m))
    if sg==0:break
    if sg==lsg:lo=m
    else:hi=m
   box=hull(lo,hi)
   assert not boxes or boxes[-1]<box
   boxes.append(box)
  assert len(boxes)==7  # Seven disjoint sign changes exhaust a monic septic.
  indices=[i for i,z in enumerate(boxes) if not (z<T or z>T)];assert len(indices)==1
  for i,j in permutations([i for i in range(7) if i not in indices],2):
   a,b,c=T,1-boxes[i],boxes[j]
   F=basis(a,c); K=list(map(ref,basis(b,1-c)))
   R=[I(-1)*c,I(1)]; R2=mul(R,R)
   def row(u,v,w):return [sum(J(mul(mul(x,y),w))) for x in u for y in v]
   base=[row(F,K,[I(1)]),row(F,K,R),row(list(map(J,F)),K,[I(1)])]
   extra=[row(list(map(der,F)),list(map(der,K)),R2),row(F,list(map(der,K)),R2)]
   assert any(valid(det(base+[v])) for v in extra), (float(T),i,j)
   count+=1
  print(f"scale near {float(T.mid):.10f}: {count} assignments excluded", flush=True)
 assert count==270


def check_seventh_repeat_finiteness(m):
 # z is the repeated seventh clock; u describes the other two early clocks.
 z,u=s.symbols('z u')
 if m==1:
  Q=(X-z)*(X**2+z*X+u*z**2)
  n,d=15*u,10*u-4
 else:
  Q=(X-z)*(X**2-u*z*X-u*z**2)
  n,d=2*(1+u),3*(1-u)
 polys=(D(6),D(5),X*D(6))
 rem=[s.Poly(s.rem(f,Q,X),X) for f in polys]
 M=s.Matrix([[f.nth(k) for f in rem] for k in range(3)])
 M=M.col_join(s.Matrix([[sum(c*(n*z)**k*d**(7-k)
   for (k,),c in s.Poly(f,X).terms()) for f in polys]]))
 def minor(rows):
  f=M.extract(rows,range(3)).det(method='domain-ge')
  return s.Poly(f,z,u).clear_denoms()[1].primitive()[1]
 F,G=minor([0,1,2]),minor([1,2,3])
 assert F.degree_list()==(15,5) and G.degree_list()==(15,12)
 assert s.Poly(F.as_expr().subs(z,0),u).degree()==0
 f,g=[s.Poly(H.as_expr().subs(u,2),z,modulus=1009) for H in (F,G)]
 assert f.degree()==g.degree()==15 and f.gcd(g).degree()==0
 print(f"monomial degree {m}: seventh-repeat resultant is not identically zero")

if __name__ == '__main__':
 for m, total, product in ((1,-1,-s.Rational(4,5)),(3,s.Rational(1,5),-s.Rational(1,5))):
  print(f'monomial degree {m}',flush=True)
  check_hulls(total,product)
  check_seventh_repeat_finiteness(m)
