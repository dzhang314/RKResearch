"""Independent forward proof-size experiment; actual original basis coefficients only."""
from functools import lru_cache
from itertools import combinations,product
from math import factorial,prod
import json
from pathlib import Path
root=Path(__file__).resolve().parent.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
archive=json.loads((root/'candidates.json').read_text())
def add(a,b):
 return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def scale(a,k):return tuple(k*v for v in a)
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b): return tuple(sum(a[i]*b[k-i] for i in range(max(0,k+1-len(b)),min(len(a),k+1))) for k in range(len(a)+len(b)-1))
def hor(a,x):
 v=0
 for c in reversed(a):v=v*x+c
 return v
@lru_cache(None)
def leaf(w,j=0):
 if not w:return (40320//factorial(j+1),)
 c,u=w[0],w[1:]
 if c=='N':return sub(leaf(u,j+1),(0,)+leaf(u,j))
 if c=='C':return scale(leaf(u,j+1),j+1)
 if c=='I':return scale(leaf(u,j),-1)
 raise ValueError(c)
def leafat(marks):
 z=['N']*7
 for p,c in marks:z[p]='IC'[not c]
 return leaf(tuple(z))
def coeff(E,L,bits):
 E=tuple(zip(E,bits));L=tuple(zip(L,bits[len(E):]))
 return sub(mul(leafat(()),leafat(E+L)),mul(leafat(E),leafat(L)))
class H:
 def __init__(self,P,Z=None):
  if Z is not None:self.b,self.v=P,Z
  else:self.b,self.v=sum(map(abs,P)),hor(P,self.B)
 def __add__(u,v):return H(u.b+v.b,u.v+v.v)
 def __sub__(u,v):return H(u.b+v.b,u.v-v.v)
 def __mul__(u,v):return H(u.b*v.b,u.v*v.v)
 def __neg__(u):return H(u.b,-u.v)
 def __pow__(u,k):return H(u.b**k,u.v**k)
def coefPlane(s): # bit from least significant position for first tensor axis
 a,k,l,d=s
 def f(e,ls):
  n=len(e)+len(ls)
  return tuple(coeff(e,ls,tuple((m>>i)&1 for i in range(n))) for m in range(1<<n))
 return f((a,),(l-1,)),f((a,),(d-1,)),f((k,),(d-1,)),f((a,),(l-1,d-1)),f((a,k),(d-1,))
def shape(p,cls):
 B,C,D,F,G=(tuple(cls(k) for k in b) for b in p)
 z,o=cls((0,)),cls((1,))
 U=((z,o),(o,z))
 def move(b,p):
  zz,xz,zx,xx=b
  return tuple((-(xz*x+zz*y),xx*x+zx*y) for x,y in p)
 def tr(t,p,q,r): # three homogeneous vectors each tracks own slope
  def dot(x,y,z):
   z0=(x[1]*t[0]+x[0]*t[1]); z1=(x[1]*t[2]+x[0]*t[3])
   z2=(x[1]*t[4]+x[0]*t[5]); z3=(x[1]*t[6]+x[0]*t[7])
   return z[1]*(y[1]*z0+y[0]*z1)+z[0]*(y[1]*z2+y[0]*z3)
  L=[None]*4
  for i,j,k in product(range(2),repeat=3):
   v=dot(p[i],q[j],r[k])
   if L[i+j+k] is None:L[i+j+k]=v
   else:L[i+j+k]=L[i+j+k]+v
  return L
 c=move(B,U);d=move(C,U);e=move((D[0],D[2],D[1],D[3]),d)
 x,y=tr(F,U,c,d),tr(G,U,e,d)
 def co(i,j):return x[i]*y[j]-y[i]*x[j]
 a,b,c=co(1,0),co(2,0),co(3,0);d,e,f=c+co(2,1),co(3,1),co(3,2)
 return a*(d*f-e**2)-b*(b*f-c*e)+c*(b*e-c*d)
def target(s):
 k=''.join(map(str,s));e=archive['rawResultantFactorization'][k]
 p=H((archive['rawResultantIntegerUnit'][k],))
 for k,n in e.items():p=p*H(archive['factors'][k])**n
 return p
def run():
 for K in [10,704]:
  H.B=2**K if K>10 else -1
  floors=[];sz=[];bits=[];keys=set()
  for s in combinations(range(1,7),4):
   pp=coefPlane(s);p=shape(pp,H);q=target(s)
   assert p.v==q.v, (s,int(p.v).bit_length(),int(q.v).bit_length())
   floors.append((p.b+q.b).bit_length());bits.append(p.v.bit_length());sz.append(len(str(pp)));keys.update(k for t in pp for k in t)
  print('packed_parameter',K,'required_base_bits',min(floors),max(floors),'value_bits',min(bits),max(bits),'unique_leaves',len(keys),'leaf_token_bytes',sum(len(str(p)) for p in keys),'expanded_tuple_bytes',sum(sz))
if __name__=='__main__':run()
